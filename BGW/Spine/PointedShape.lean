/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.EdgeMarks
public import BGW.Spine.PointedShapeAux
import BGW.Spine.PointedShapeQuotientAux
public import BGW.Tree.GraphMetric
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Maps.Basic

/-!
# Pointed non-plane marked shapes

Finite and locally finite plane representatives are quotiented by rooted graph isomorphisms that
transport every genuine edge mark. Finite balls determine the locally finite topology.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval BoundedContinuousFunction

namespace BGW.Spine

/-- A root-preserving graph isomorphism between the present-vertex subtypes of finite trees. -/
def IsRootedPlaneTreeIso {t s : PlaneTree} (f : t.Vertex ≃ s.Vertex) : Prop :=
  f ⟨[], PlaneTree.isVertex_nil t⟩ = ⟨[], PlaneTree.isVertex_nil s⟩ ∧
    ∀ u v, t.vertexGraph.Adj u v ↔ s.vertexGraph.Adj (f u) (f v)

/-- A root-preserving graph isomorphism between present-vertex subtypes of locally finite trees. -/
def IsRootedTreeIso {T S : Tree}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u}) : Prop :=
  f ⟨[], present_nil T⟩ = ⟨[], present_nil S⟩ ∧
    ∀ u v, TreeAdjacent T u.1 v.1 ↔ TreeAdjacent S (f u).1 (f v).1

/-- A finite representative containing exactly its genuine non-root DFS edge-mark vector. -/
abbrev PointedPlaneRep (α : Type*) := Σ t : PlaneTree, (Fin (t.size - 1) → α)

/-- View a genuine non-root DFS edge as a vertex of its underlying finite tree. -/
def pointedPlaneNonRootVertex {α : Type*} (x : PointedPlaneRep α)
    (i : Fin (x.1.size - 1)) : x.1.Vertex :=
  ⟨nonRootDfsAddress x.1 i, (PlaneTree.mem_vertices_iff _ _).mp
    (List.mem_of_mem_tail (nonRootDfsAddress_mem x.1 i))⟩

/-- A rooted graph isomorphism transporting every genuine mark between normalized finite
representatives. The target DFS index is allowed to vary with the isomorphism. -/
def PointedPlaneRepIso {α : Type*} (x y : PointedPlaneRep α) : Prop :=
  ∃ f : x.1.Vertex ≃ y.1.Vertex, IsRootedPlaneTreeIso f ∧ ∀ i, ∃ j,
    (f (pointedPlaneNonRootVertex x i)).1 = nonRootDfsAddress y.1 j ∧ x.2 i = y.2 j

/-- The isomorphism relation is reflexive. -/
private theorem pointedPlaneRepIso_refl {α : Type*} (x : PointedPlaneRep α) :
    PointedPlaneRepIso x x := by
  refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun i => ⟨i, rfl, rfl⟩⟩

/-- The isomorphism relation is symmetric. -/
private theorem pointedPlaneRepIso_symm {α : Type*} {x y : PointedPlaneRep α}
    (h : PointedPlaneRepIso x y) : PointedPlaneRepIso y x := by
  unfold PointedPlaneRepIso IsRootedPlaneTreeIso PlaneTree.Vertex at h ⊢
  obtain ⟨f, hf, hmarks⟩ := h
  refine ⟨f.symm, ⟨?_, ?_⟩, ?_⟩
  · calc
      f.symm ⟨[], PlaneTree.isVertex_nil y.1⟩ =
          f.symm (f ⟨[], PlaneTree.isVertex_nil x.1⟩) := congrArg f.symm hf.1.symm
      _ = ⟨[], PlaneTree.isVertex_nil x.1⟩ := f.symm_apply_apply _
  · intro u v
    have hadj := (hf.2 (f.symm u) (f.symm v)).symm
    have hu : f (f.symm u) = u := f.apply_symm_apply u
    have hv : f (f.symm v) = v := f.apply_symm_apply v
    rw [hu, hv] at hadj
    exact hadj
  · intro j
    let u := f.symm (pointedPlaneNonRootVertex y j)
    have hu : u.1 ≠ [] := by
      intro hu
      have hux : u = ⟨[], PlaneTree.isVertex_nil x.1⟩ := Subtype.ext hu
      have hfu : f u = pointedPlaneNonRootVertex y j := f.apply_symm_apply _
      have hroot : f u = ⟨[], PlaneTree.isVertex_nil y.1⟩ :=
        (congrArg f hux).trans hf.1
      have heq : pointedPlaneNonRootVertex y j =
          ⟨[], PlaneTree.isVertex_nil y.1⟩ := hfu.symm.trans hroot
      exact nonRootDfsAddress_ne_nil y.1 j (congrArg Subtype.val heq)
    let i := pointedPlaneIndexOfVertex u hu
    refine ⟨i, ?_, ?_⟩
    · exact (nonRootDfsAddress_pointedPlaneIndexOfVertex u hu).symm
    · obtain ⟨j', hj'addr, hj'mark⟩ := hmarks i
      have hsource : pointedPlaneNonRootVertex x i = u := by
        apply Subtype.ext
        exact nonRootDfsAddress_pointedPlaneIndexOfVertex u hu
      rw [hsource] at hj'addr
      have hfu : f u = pointedPlaneNonRootVertex y j := f.apply_symm_apply _
      have hy : pointedPlaneNonRootVertex y j = pointedPlaneNonRootVertex y j' := by
        apply Subtype.ext
        exact (congrArg Subtype.val hfu.symm).trans hj'addr
      have hjj : j = j' := nonRootDfsAddress_injective y.1 (congrArg Subtype.val hy)
      simpa [hjj] using hj'mark.symm

/-- The isomorphism relation is transitive. -/
private theorem pointedPlaneRepIso_trans {α : Type*} {x y z : PointedPlaneRep α}
    (hxy : PointedPlaneRepIso x y) (hyz : PointedPlaneRepIso y z) :
    PointedPlaneRepIso x z := by
  unfold PointedPlaneRepIso IsRootedPlaneTreeIso PlaneTree.Vertex at hxy hyz ⊢
  obtain ⟨f, hf, hxf⟩ := hxy
  obtain ⟨g, hg, hyg⟩ := hyz
  refine ⟨f.trans g, ⟨?_, ?_⟩, ?_⟩
  · change g (f _) = _
    rw [hf.1, hg.1]
  · intro u v
    exact (hf.2 u v).trans (hg.2 (f u) (f v))
  · intro i
    obtain ⟨j, hjaddr, hjmark⟩ := hxf i
    obtain ⟨k, hkaddr, hkmark⟩ := hyg j
    refine ⟨k, ?_, hjmark.trans hkmark⟩
    change (g (f (pointedPlaneNonRootVertex x i))).1 = nonRootDfsAddress z.1 k
    calc
      (g (f (pointedPlaneNonRootVertex x i))).1 =
          (g (pointedPlaneNonRootVertex y j)).1 :=
        congrArg (fun w => (g w).1) (Subtype.ext hjaddr)
      _ = nonRootDfsAddress z.1 k := hkaddr

/-- Rooted marked isomorphism is an equivalence on normalized finite representatives. -/
theorem pointedPlaneRepIso_equivalence (α : Type*) :
    Equivalence (@PointedPlaneRepIso α) where
  refl := pointedPlaneRepIso_refl
  symm := pointedPlaneRepIso_symm
  trans := pointedPlaneRepIso_trans

/-- The isomorphism setoid used for finite pointed marked shapes. -/
def pointedPlaneRepSetoid (α : Type*) : Setoid (PointedPlaneRep α) where
  r := PointedPlaneRepIso
  iseqv := pointedPlaneRepIso_equivalence α

/-- Finite pointed non-plane edge-marked trees: normalized plane representatives modulo rooted
mark-preserving graph isomorphism. -/
def PointedEdgeMarkedPlaneTree (α : Type*) := Quotient (pointedPlaneRepSetoid α)

/-- The finite quotient projection on normalized representatives. -/
def pointedPlaneMk {α : Type*} (x : PointedPlaneRep α) : PointedEdgeMarkedPlaneTree α :=
  @Quotient.mk _ (pointedPlaneRepSetoid α) x

/-- Equality of normalized finite quotient representatives is rooted mark-preserving isomorphism. -/
theorem pointedPlaneMk_eq_iff {α : Type*} (x y : PointedPlaneRep α) :
    pointedPlaneMk x = pointedPlaneMk y ↔ PointedPlaneRepIso x y := by
  exact Quotient.eq

/-- Convert an existing raw finite marked plane representative to its normalized genuine-edge
representative. Root and absent coordinates are discarded. -/
def pointedPlaneShape {α : Type*} (x : EdgeMarkedPlaneTree α) :
    PointedEdgeMarkedPlaneTree α :=
  pointedPlaneMk ⟨x.1, planeEdgeMarkVector x.1 x.2⟩

/-- Exact mark transport by a rooted graph isomorphism of existing raw finite marked carriers.
No condition is imposed at the root or at absent addresses. -/
def PointedPlaneMarkedIso {α : Type*} (x y : EdgeMarkedPlaneTree α) : Prop :=
  ∃ f : x.1.Vertex ≃ y.1.Vertex, IsRootedPlaneTreeIso f ∧
    ∀ (u : List ℕ) (hu : x.1.IsVertex u), u ≠ [] → x.2 u = y.2 (f ⟨u, hu⟩).1

/-- Rooted marked isomorphism unfolds to root preservation, graph-isomorphism transport, and
transport of every genuine non-root mark. -/
theorem pointedPlaneMarkedIso_iff {α : Type*} (x y : EdgeMarkedPlaneTree α) :
    PointedPlaneMarkedIso x y ↔
      ∃ f : x.1.Vertex ≃ y.1.Vertex,
        (f ⟨[], PlaneTree.isVertex_nil x.1⟩ = ⟨[], PlaneTree.isVertex_nil y.1⟩ ∧
          ∀ u v, x.1.vertexGraph.Adj u v ↔ y.1.vertexGraph.Adj (f u) (f v)) ∧
        ∀ (u : List ℕ) (hu : x.1.IsVertex u), u ≠ [] →
          x.2 u = y.2 (f ⟨u, hu⟩).1 := by
  rfl

/-- Equality of finite pointed shapes is exactly rooted isomorphism with genuine-mark transport.
This is the extensionality criterion used by the asymmetric test case. -/
theorem pointedPlaneShape_eq_iff {α : Type*} (x y : EdgeMarkedPlaneTree α) :
    pointedPlaneShape x = pointedPlaneShape y ↔ PointedPlaneMarkedIso x y := by
  rw [pointedPlaneShape, pointedPlaneShape, pointedPlaneMk_eq_iff]
  constructor
  · rintro ⟨f, hf, hmarks⟩
    refine ⟨f, hf, ?_⟩
    intro u hu hne
    let i := pointedPlaneIndexOfVertex ⟨u, hu⟩ hne
    obtain ⟨j, hjaddr, hjmark⟩ := hmarks i
    have hui : nonRootDfsAddress x.1 i = u :=
      nonRootDfsAddress_pointedPlaneIndexOfVertex ⟨u, hu⟩ hne
    have hup : pointedPlaneNonRootVertex
        (⟨x.1, planeEdgeMarkVector x.1 x.2⟩ : PointedPlaneRep α) i = ⟨u, hu⟩ :=
      Subtype.ext hui
    calc
      x.2 u = x.2 (nonRootDfsAddress x.1 i) := congrArg x.2 hui.symm
      _ = y.2 (nonRootDfsAddress y.1 j) := hjmark
      _ = y.2 (f (pointedPlaneNonRootVertex
        (⟨x.1, planeEdgeMarkVector x.1 x.2⟩ : PointedPlaneRep α) i)).1 :=
          congrArg y.2 hjaddr.symm
      _ = y.2 (f ⟨u, hu⟩).1 := by rw [hup]
  · rintro ⟨f, hf, hmarks⟩
    refine ⟨f, hf, ?_⟩
    intro i
    let v := pointedPlaneNonRootVertex (⟨x.1, planeEdgeMarkVector x.1 x.2⟩ :
      PointedPlaneRep α) i
    have hfv : (f v).1 ≠ [] := by
      intro hnil
      have hroot : f v = f ⟨[], PlaneTree.isVertex_nil x.1⟩ := by
        apply Subtype.ext
        exact hnil.trans (congrArg Subtype.val hf.1).symm
      have hv := congrArg Subtype.val (f.injective hroot)
      exact nonRootDfsAddress_ne_nil x.1 i hv
    let j := pointedPlaneIndexOfVertex (f v) hfv
    refine ⟨j, (nonRootDfsAddress_pointedPlaneIndexOfVertex (f v) hfv).symm, ?_⟩
    change x.2 (nonRootDfsAddress x.1 i) = y.2 (nonRootDfsAddress y.1 j)
    rw [nonRootDfsAddress_pointedPlaneIndexOfVertex (f v) hfv]
    exact hmarks _ v.2 (nonRootDfsAddress_ne_nil x.1 i)

/-- The canonical finite singleton. Its `Fin 0` mark vector is empty and needs no default mark. -/
def pointedPlaneSingleton (α : Type*) : PointedEdgeMarkedPlaneTree α :=
  pointedPlaneMk ⟨PlaneTree.leaf, Fin.elim0⟩

/-- The finite quotient topology: separately, each unmarked finite tree carries its genuine-edge
vector topology; the rooted finite automorphism quotient is then taken. -/
instance pointedPlaneTopologicalSpace (α : Type*) [TopologicalSpace α] :
    TopologicalSpace (PointedEdgeMarkedPlaneTree α) :=
  instTopologicalSpaceQuotient

/-- The finite quotient carries the Borel σ-algebra of its genuine-edge-vector quotient
topology. -/
instance pointedPlaneMeasurableSpace (α : Type*) [TopologicalSpace α] :
    MeasurableSpace (PointedEdgeMarkedPlaneTree α) :=
  borel _

/-- The finite measurable structure is exactly the Borel structure of the quotient topology. -/
instance pointedPlaneBorelSpace (α : Type*) [TopologicalSpace α] :
    BorelSpace (PointedEdgeMarkedPlaneTree α) :=
  ⟨rfl⟩

/-- Transport a target mark vector back to the source along chosen target indices. -/
private def pointedPlaneRepTransport {α : Type*} {x y : PointedPlaneRep α}
    (j : Fin (x.1.size - 1) → Fin (y.1.size - 1)) (z : Fin (y.1.size - 1) → α) :
    Fin (x.1.size - 1) → α :=
  fun i => z (j i)

/-- Reindexing a mark vector is continuous. -/
private theorem continuous_pointedPlaneRepTransport {α : Type*} [TopologicalSpace α]
    {x y : PointedPlaneRep α} (j : Fin (x.1.size - 1) → Fin (y.1.size - 1)) :
    Continuous (pointedPlaneRepTransport j) := by
  exact continuous_pi fun i => continuous_apply (j i)

/-- A rooted graph isomorphism cannot send a genuine non-root edge vertex to the root. -/
private theorem pointedPlaneRootedIso_image_ne_nil {α β : Type*}
    {x : PointedPlaneRep α} {y : PointedPlaneRep β} {f : x.1.Vertex ≃ y.1.Vertex}
    (hf : IsRootedPlaneTreeIso f) (i : Fin (x.1.size - 1)) :
    (f (pointedPlaneNonRootVertex x i)).1 ≠ [] := by
  intro hnil
  have hroot : f (pointedPlaneNonRootVertex x i) =
      f ⟨[], PlaneTree.isVertex_nil x.1⟩ := by
    apply Subtype.ext
    exact hnil.trans (congrArg Subtype.val hf.1).symm
  exact nonRootDfsAddress_ne_nil x.1 i (congrArg Subtype.val (f.injective hroot))

/-- The target DFS index selected by a rooted graph isomorphism. -/
private def pointedPlaneIsoIndex {t s : PlaneTree} (f : t.Vertex ≃ s.Vertex)
    (hf : IsRootedPlaneTreeIso f) (i : Fin (t.size - 1)) : Fin (s.size - 1) :=
  pointedPlaneIndexOfVertex
    (f (pointedPlaneNonRootVertex (⟨t, fun _ => ()⟩ : PointedPlaneRep Unit) i))
    (pointedPlaneRootedIso_image_ne_nil
      (x := (⟨t, fun _ => ()⟩ : PointedPlaneRep Unit))
      (y := (⟨s, fun _ => ()⟩ : PointedPlaneRep Unit)) (f := f) hf i)

/-- The canonical target index has exactly the address selected by the graph isomorphism. -/
private theorem nonRootDfsAddress_pointedPlaneIsoIndex {t s : PlaneTree}
    (f : t.Vertex ≃ s.Vertex) (hf : IsRootedPlaneTreeIso f) (i : Fin (t.size - 1)) :
    nonRootDfsAddress s (pointedPlaneIsoIndex f hf i) =
      (f (pointedPlaneNonRootVertex (⟨t, fun _ => ()⟩ : PointedPlaneRep Unit) i)).1 :=
  by
  unfold pointedPlaneIsoIndex
  exact nonRootDfsAddress_pointedPlaneIndexOfVertex _ _

/-- The vertex subtype of a finite plane tree is finite. -/
private theorem finitePlaneTreeVertex (t : PlaneTree) : Finite t.Vertex := by
  let _ : Finite {u // u ∈ t.vertices} := t.vertices.finite_toSet
  let e : t.Vertex ≃ {u // u ∈ t.vertices} := {
    toFun := fun u => ⟨u.1, (PlaneTree.mem_vertices_iff t u.1).mpr u.2⟩
    invFun := fun u => ⟨u.1, (PlaneTree.mem_vertices_iff t u.1).mp u.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Finite.of_equiv _ e.symm

/-- The graph of reindexing a finite mark vector is closed. -/
private theorem isClosed_fin_reindex_graph {α : Type*} [TopologicalSpace α] [T2Space α]
    {m n : ℕ} (j : Fin m → Fin n) :
    IsClosed {p : (Fin m → α) × (Fin n → α) | p.1 = fun i => p.2 (j i)} := by
  apply isClosed_eq continuous_fst
  exact continuous_pi fun i => (continuous_apply (j i)).comp continuous_snd

/-- On two fixed plane-tree fibres, rooted marked isomorphism is a finite union of closed graphs
of continuous mark-transport maps. -/
private theorem isClosed_pointedPlaneRepIso_fibre {α : Type*} [TopologicalSpace α]
    [T2Space α] (t s : PlaneTree) :
    IsClosed {p : (Fin (t.size - 1) → α) × (Fin (s.size - 1) → α) |
      PointedPlaneRepIso ⟨t, p.1⟩ ⟨s, p.2⟩} := by
  let _ : Finite t.Vertex := finitePlaneTreeVertex t
  let _ : Finite s.Vertex := finitePlaneTreeVertex s
  let D := {f : t.Vertex ≃ s.Vertex // IsRootedPlaneTreeIso f}
  let C : Set ((Fin (t.size - 1) → α) × (Fin (s.size - 1) → α)) :=
    {p | PointedPlaneRepIso ⟨t, p.1⟩ ⟨s, p.2⟩}
  have hC : C = ⋃ f : D, {p : (Fin (t.size - 1) → α) × (Fin (s.size - 1) → α) |
      p.1 = pointedPlaneRepTransport (x := ⟨t, p.1⟩) (y := ⟨s, p.2⟩)
        (pointedPlaneIsoIndex f.1 f.2) p.2} := by
    ext p
    constructor
    · rintro ⟨f, hf, hmarks⟩
      refine Set.mem_iUnion.mpr ⟨⟨f, hf⟩, ?_⟩
      funext i
      obtain ⟨j, hjaddr, hjmark⟩ := hmarks i
      have hj : pointedPlaneIsoIndex f hf i = j :=
        nonRootDfsAddress_injective s
          ((nonRootDfsAddress_pointedPlaneIsoIndex f hf i).trans hjaddr)
      simpa only [pointedPlaneRepTransport, hj] using hjmark
    · intro hp
      obtain ⟨f, hp⟩ := Set.mem_iUnion.mp hp
      refine ⟨f.1, f.2, fun i => ⟨pointedPlaneIsoIndex f.1 f.2 i, ?_, ?_⟩⟩
      · exact (nonRootDfsAddress_pointedPlaneIsoIndex f.1 f.2 i).symm
      · exact congrFun hp i
  change IsClosed C
  rw [hC]
  apply isClosed_iUnion_of_finite
  intro f
  change IsClosed {p : (Fin (t.size - 1) → α) × (Fin (s.size - 1) → α) |
    p.1 = fun i => p.2 (pointedPlaneIsoIndex f.1 f.2 i)}
  exact isClosed_fin_reindex_graph (pointedPlaneIsoIndex f.1 f.2)

/-- The finite quotient projection is open: an isomorphism transports small mark-vector
neighborhoods while preserving the underlying unmarked plane tree. -/
private theorem isOpenMap_pointedPlaneMk {α : Type*} [TopologicalSpace α] :
    IsOpenMap (pointedPlaneMk : PointedPlaneRep α → PointedEdgeMarkedPlaneTree α) := by
  intro U hU
  change IsOpen[instTopologicalSpaceQuotient] (pointedPlaneMk '' U)
  rw [isOpen_coinduced, isOpen_sigma_iff]
  intro t
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  obtain ⟨x, hxU, heq⟩ := hz
  have h : PointedPlaneRepIso x ⟨t, z⟩ := (pointedPlaneMk_eq_iff _ _).mp heq
  obtain ⟨f, hf, hmarks⟩ := h
  let j := fun i => Classical.choose (hmarks i)
  let F := pointedPlaneRepTransport j
  refine ⟨F ⁻¹' ((fun z : Fin (x.1.size - 1) → α =>
    (⟨x.1, z⟩ : PointedPlaneRep α)) ⁻¹' U), ?_, ?_, ?_⟩
  · intro z' hz'
    change (⟨x.1, F z'⟩ : PointedPlaneRep α) ∈ U at hz'
    refine ⟨⟨x.1, F z'⟩, hz', ?_⟩
    apply (pointedPlaneMk_eq_iff _ _).mpr
    refine ⟨f, hf, fun i => ⟨j i, ?_, rfl⟩⟩
    exact (Classical.choose_spec (hmarks i)).1
  · exact (continuous_pointedPlaneRepTransport j).isOpen_preimage _
      ((isOpen_sigma_iff.mp hU) x.1)
  · change ⟨x.1, F z⟩ ∈ U
    have hvec : F z = x.2 := by
      funext i
      exact (Classical.choose_spec (hmarks i)).2.symm
    simpa only [hvec] using hxU

/-- Rooted marked isomorphism is closed in the product of the representative space with itself. -/
private theorem isClosed_pointedPlaneRepIso_relation {α : Type*} [TopologicalSpace α]
    [T2Space α] :
    IsClosed {p : PointedPlaneRep α × PointedPlaneRep α | PointedPlaneRepIso p.1 p.2} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨x, y⟩ hxy
  change ¬PointedPlaneRepIso x y at hxy
  let C : Set ((Fin (x.1.size - 1) → α) × (Fin (y.1.size - 1) → α)) :=
    {p | PointedPlaneRepIso ⟨x.1, p.1⟩ ⟨y.1, p.2⟩}
  have hC : IsClosed C := isClosed_pointedPlaneRepIso_fibre x.1 y.1
  have hxC : (x.2, y.2) ∈ Cᶜ := hxy
  obtain ⟨A, B, hA, hB, hxA, hyB, hsub⟩ :=
    isOpen_prod_iff.mp hC.isOpen_compl x.2 y.2 hxC
  refine ⟨(Sigma.mk x.1 '' A) ×ˢ (Sigma.mk y.1 '' B), ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨⟨a', haA, rfl⟩, ⟨b', hbB, rfl⟩⟩ hab
    have hc : (a', b') ∈ C := hab
    exact hsub ⟨haA, hbB⟩ hc
  · exact (@isOpenMap_sigmaMk PlaneTree (fun t => (Fin (t.size - 1) → α))
      (fun _ => inferInstance) x.1 A hA).prod
      (@isOpenMap_sigmaMk PlaneTree (fun t => (Fin (t.size - 1) → α))
      (fun _ => inferInstance) y.1 B hB)
  · exact ⟨⟨x.2, hxA, rfl⟩, ⟨y.2, hyB, rfl⟩⟩

/-- Finite pointed shapes form a Hausdorff space when the mark topology is Hausdorff. -/
instance pointedPlaneT2Space (α : Type*) [TopologicalSpace α] [T2Space α] :
    T2Space (PointedEdgeMarkedPlaneTree α) := by
  let hπ : IsOpenQuotientMap
      (pointedPlaneMk : PointedPlaneRep α → PointedEdgeMarkedPlaneTree α) :=
    ⟨Quotient.mk_surjective, continuous_quot_mk, isOpenMap_pointedPlaneMk⟩
  apply (t2Space_iff_of_isOpenQuotientMap hπ).mpr
  have heq : {p : PointedPlaneRep α × PointedPlaneRep α |
      pointedPlaneMk p.1 = pointedPlaneMk p.2} =
      {p | PointedPlaneRepIso p.1 p.2} := by
    ext ⟨x, y⟩
    exact pointedPlaneMk_eq_iff x y
  rw [heq]
  exact isClosed_pointedPlaneRepIso_relation

/-- The finite quotient projection is open; this exposes finite-fibre topology to clients. -/
theorem pointedPlaneMk_isOpenMap {α : Type*} [TopologicalSpace α] :
    IsOpenMap (pointedPlaneMk : PointedPlaneRep α → PointedEdgeMarkedPlaneTree α) :=
  isOpenMap_pointedPlaneMk

/-- Finite pointed shapes inherit second countability from their mark space: unmarked finite trees
are countable and each mark vector is finite-dimensional modulo a finite rooted automorphism
group. -/
instance pointedPlaneSecondCountableTopology (α : Type*) [TopologicalSpace α]
    [SecondCountableTopology α] :
    SecondCountableTopology (PointedEdgeMarkedPlaneTree α) := by
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    ⟨Quotient.mk_surjective, continuous_quot_mk, isOpenMap_pointedPlaneMk⟩

/-- The unmarked finite pointed carrier, represented with the one-point mark type. -/
abbrev PointedPlaneTree := PointedEdgeMarkedPlaneTree Unit

/-- Forgetting real labels leaves a countable set of unmarked finite pointed shapes. -/
instance pointedPlaneTreeCountable : Countable PointedPlaneTree :=
  inferInstanceAs (Countable (Quotient (pointedPlaneRepSetoid Unit)))

/-- Exact mark transport by a rooted graph isomorphism of raw locally finite marked carriers.
Root and absent marks are deliberately unobserved. -/
def PointedMarkedIso {α : Type*} (x y : EdgeMarkedTree α) : Prop :=
  ∃ f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u},
    IsRootedTreeIso f ∧
      ∀ (u : Address) (hu : Present x.1 u), u ≠ [] → x.2 u = y.2 (f ⟨u, hu⟩).1

/-- A rooted locally finite graph isomorphism preserves non-root vertices. -/
private theorem rootedTreeIso_image_ne_nil {α β : Type*} {x : EdgeMarkedTree α}
    {y : EdgeMarkedTree β} {f : {u : Address // Present x.1 u} ≃
      {u : Address // Present y.1 u}} (hf : IsRootedTreeIso f)
    (u : Address) (hu : Present x.1 u) (hne : u ≠ []) : (f ⟨u, hu⟩).1 ≠ [] := by
  intro hnil
  have hroot : f ⟨u, hu⟩ = f ⟨[], present_nil x.1⟩ := by
    apply Subtype.ext
    exact hnil.trans (congrArg Subtype.val hf.1).symm
  exact hne (congrArg Subtype.val (f.injective hroot))

/-- Rooted marked isomorphism is reflexive, symmetric, and transitive. -/
private theorem pointedMarkedIso_equivalence (α : Type*) :
    Equivalence (@PointedMarkedIso α) := by
  refine { refl := ?_, symm := ?_, trans := ?_ }
  · intro x
    exact ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun _ _ _ => rfl⟩
  · intro x y h
    obtain ⟨f, hf, hmarks⟩ := h
    refine ⟨f.symm, ⟨?_, ?_⟩, ?_⟩
    · calc
        f.symm ⟨[], present_nil y.1⟩ = f.symm (f ⟨[], present_nil x.1⟩) :=
          congrArg f.symm hf.1.symm
        _ = ⟨[], present_nil x.1⟩ := f.symm_apply_apply _
    · intro u v
      have hadj := (hf.2 (f.symm u) (f.symm v)).symm
      have hu : f (f.symm u) = u := f.apply_symm_apply u
      have hv : f (f.symm v) = v := f.apply_symm_apply v
      rw [hu, hv] at hadj
      exact hadj
    · intro v hv hne
      have hu : (f.symm ⟨v, hv⟩).1 ≠ [] := by
        intro hnil
        have heq : f.symm ⟨v, hv⟩ = ⟨[], present_nil x.1⟩ := Subtype.ext hnil
        have heq' : (⟨v, hv⟩ : {u : Address // Present y.1 u}) =
            ⟨[], present_nil y.1⟩ := by
          calc
            ⟨v, hv⟩ = f (f.symm ⟨v, hv⟩) := (f.apply_symm_apply _).symm
            _ = f ⟨[], present_nil x.1⟩ := congrArg f heq
            _ = ⟨[], present_nil y.1⟩ := hf.1
        exact hne (congrArg Subtype.val heq')
      have h := hmarks (f.symm ⟨v, hv⟩).1 (f.symm ⟨v, hv⟩).2 hu
      simpa only [f.apply_symm_apply] using h.symm
  · intro x y z hxy hyz
    obtain ⟨f, hf, hmarks⟩ := hxy
    obtain ⟨g, hg, hmarks'⟩ := hyz
    refine ⟨f.trans g, ⟨?_, ?_⟩, ?_⟩
    · change g (f _) = _
      rw [hf.1, hg.1]
    · intro u v
      exact (hf.2 u v).trans (hg.2 (f u) (f v))
    · intro u hu hne
      have hfu := rootedTreeIso_image_ne_nil hf u hu hne
      exact (hmarks u hu hne).trans
        (hmarks' (f ⟨u, hu⟩).1 (f ⟨u, hu⟩).2 hfu)

/-- The rooted marked graph-isomorphism setoid on locally finite representatives. -/
def pointedMarkedSetoid (α : Type*) : Setoid (EdgeMarkedTree α) where
  r := PointedMarkedIso
  iseqv := by exact pointedMarkedIso_equivalence α

/-- Locally finite pointed non-plane edge-marked trees, as a quotient of the existing
`EdgeMarkedTree` carrier. -/
def PointedEdgeMarkedTree (α : Type*) := Quotient (pointedMarkedSetoid α)

/-- Forget plane order while retaining the root, the graph, and every genuine edge mark. -/
def pointedShape {α : Type*} (x : EdgeMarkedTree α) : PointedEdgeMarkedTree α :=
  @Quotient.mk _ (pointedMarkedSetoid α) x

/-- Equality of pointed shapes is characterized by a root-preserving graph isomorphism of present
vertices transporting every genuine edge mark. -/
theorem pointedShape_eq_iff {α : Type*} (x y : EdgeMarkedTree α) :
    pointedShape x = pointedShape y ↔ PointedMarkedIso x y := by
  exact Quotient.eq

/-- Truncation respects rooted marked graph isomorphism, so finite balls descend to quotients. -/
private theorem pointedMarkedIso_markedTruncate {α : Type*} (k : ℕ) {x y : EdgeMarkedTree α}
    (h : PointedMarkedIso x y) :
    PointedPlaneMarkedIso (markedTruncate k x) (markedTruncate k y) := by
  obtain ⟨f, hf, hmarks⟩ := h
  have hroot : f (pointedRootVertex x.1) = pointedRootVertex y.1 := hf.1
  have hadj : ∀ u v, PointedParentAdjacent x.1 u.1 v.1 ↔
      PointedParentAdjacent y.1 (f u).1 (f v).1 := hf.2
  let F := pointedTruncateIso k f hroot hadj
  refine ⟨F, ⟨pointedTruncateIso_root f hroot hadj,
    pointedTruncateIso_adj f hroot hadj⟩, ?_⟩
  intro u hu hne
  change x.2 (PlaneTree.positiveAddress u) =
    y.2 (PlaneTree.positiveAddress (F ⟨u, hu⟩).1)
  have hp := ((pointed_isVertex_truncate_iff x.1 k u).mp hu).1
  have hpos : PlaneTree.positiveAddress u ≠ [] := by
    simpa [PlaneTree.positiveAddress] using hne
  rw [pointed_positiveAddress_truncateIso f hroot hadj ⟨u, hu⟩]
  exact hmarks _ hp hpos

/-- The radius-`k` pointed ball, using the existing `markedTruncate` and `positiveAddress`
representation. -/
def pointedTruncate {α : Type*} (k : ℕ) :
    PointedEdgeMarkedTree α → PointedEdgeMarkedPlaneTree α :=
  Quotient.lift (fun x => pointedPlaneShape (markedTruncate k x)) (by
    intro x y h
    exact (pointedPlaneShape_eq_iff _ _).mpr (pointedMarkedIso_markedTruncate k h))

/-- Truncating a quotient representative is the quotient of its existing marked truncation. -/
@[simp] theorem pointedTruncate_shape {α : Type*} (k : ℕ) (x : EdgeMarkedTree α) :
    pointedTruncate k (pointedShape x) = pointedPlaneShape (markedTruncate k x) := by
  rfl

/-- Radius zero has no genuine edges and hence is the canonical singleton. -/
@[simp] theorem pointedTruncate_zero {α : Type*} (q : PointedEdgeMarkedTree α) :
    pointedTruncate 0 q = pointedPlaneSingleton α := by
  refine Quotient.inductionOn q ?_
  intro x
  apply (pointedPlaneMk_eq_iff _ _).mpr
  exact ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun i => Fin.elim0 i⟩

/-- The locally finite topology is initial for all pointed finite-ball maps. -/
instance pointedTopologicalSpace (α : Type*) [TopologicalSpace α] :
    TopologicalSpace (PointedEdgeMarkedTree α) :=
  ⨅ k : ℕ, TopologicalSpace.induced (pointedTruncate k) inferInstance

/-- The locally finite quotient carries the Borel σ-algebra of its finite-ball topology. -/
instance pointedMeasurableSpace (α : Type*) [TopologicalSpace α] :
    MeasurableSpace (PointedEdgeMarkedTree α) :=
  borel _

/-- The locally finite measurable structure is exactly the Borel structure of the local
shape-and-marks topology. -/
instance pointedBorelSpace (α : Type*) [TopologicalSpace α] :
    BorelSpace (PointedEdgeMarkedTree α) :=
  ⟨rfl⟩

/-- Every finite-ball projection is continuous for the initial finite-ball topology. -/
theorem continuous_pointedTruncate {α : Type*} [TopologicalSpace α] (k : ℕ) :
    Continuous (pointedTruncate k : PointedEdgeMarkedTree α → _) := by
  exact continuous_iInf_dom continuous_induced_dom

/-- The normalized representative of a raw marked truncation is continuous. -/
private theorem continuous_pointedTruncateRep {α : Type*} [TopologicalSpace α] (k : ℕ) :
    Continuous (fun x : EdgeMarkedTree α =>
      (⟨truncate k x.1, edgeMarkVector (truncate k x.1) x.2⟩ : PointedPlaneRep α)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_sigma_iff] at hU
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let t := truncate k x.1
  refine ⟨{y | truncate k y.1 = t} ∩
    (fun y : EdgeMarkedTree α => edgeMarkVector t y.2) ⁻¹'
      ((fun z : Fin (t.size - 1) → α => (⟨t, z⟩ : PointedPlaneRep α)) ⁻¹' U),
      ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyU⟩
    change (⟨truncate k y.1, edgeMarkVector (truncate k y.1) y.2⟩ :
      PointedPlaneRep α) ∈ U
    rw [hy]
    exact hyU
  · have htU : IsOpen ((fun z : Fin (t.size - 1) → α =>
        (⟨t, z⟩ : PointedPlaneRep α)) ⁻¹' U) := hU t
    exact ((pointed_isOpen_truncate_eq k t).preimage continuous_fst).inter
      (((continuous_edgeMarkVector t).comp continuous_snd).isOpen_preimage _ htU)
  · exact ⟨rfl, hx⟩

/-- The quotient projection from raw locally finite marked trees is continuous. In particular,
raw root and absent fields cannot contribute to convergence. -/
theorem continuous_pointedShape {α : Type*} [TopologicalSpace α] :
    Continuous (pointedShape : EdgeMarkedTree α → PointedEdgeMarkedTree α) := by
  rw [continuous_iInf_rng]
  intro k
  apply continuous_induced_rng.mpr
  change @Continuous _ _ _ (pointedPlaneTopologicalSpace α) (pointedTruncate k ∘ pointedShape)
  change Continuous (fun x : EdgeMarkedTree α => pointedPlaneShape (markedTruncate k x))
  have hfun : (fun x : EdgeMarkedTree α => pointedPlaneShape (markedTruncate k x)) =
      (fun x => pointedPlaneMk ⟨truncate k x.1, edgeMarkVector (truncate k x.1) x.2⟩) := by
    funext x
    rw [pointedPlaneShape, markedTruncate_fst,
      edgeMarkVector_eq_planeEdgeMarkVector_markedTruncate]
  rw [hfun]
  exact continuous_quot_mk.comp (continuous_pointedTruncateRep (α := α) k)

/-- The quotient projection is Borel measurable when the mark σ-algebra is its Borel σ-algebra. -/
theorem measurable_pointedShape {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] :
    Measurable (pointedShape : EdgeMarkedTree α → PointedEdgeMarkedTree α) := by
  exact continuous_pointedShape.measurable

/-- Finite-ball convergence means eventual rooted unmarked isomorphism with all matched real label
errors below every positive `ε`. When the edge vector is empty the label condition is vacuous. -/
def PointedPlaneRepClose (ε : ℝ) (x y : PointedPlaneRep ℝ) : Prop :=
  ∃ f : x.1.Vertex ≃ y.1.Vertex, IsRootedPlaneTreeIso f ∧ ∀ i, ∃ j,
    (f (pointedPlaneNonRootVertex x i)).1 = nonRootDfsAddress y.1 j ∧
      dist (x.2 i) (y.2 j) < ε

/-- Finite matching unfolds to a rooted graph isomorphism and matched genuine-label errors. -/
theorem pointedPlaneRepClose_iff (ε : ℝ) (x y : PointedPlaneRep ℝ) :
    PointedPlaneRepClose ε x y ↔
      ∃ f : x.1.Vertex ≃ y.1.Vertex,
        (f ⟨[], PlaneTree.isVertex_nil x.1⟩ = ⟨[], PlaneTree.isVertex_nil y.1⟩ ∧
          ∀ u v, x.1.vertexGraph.Adj u v ↔ y.1.vertexGraph.Adj (f u) (f v)) ∧
        ∀ i, ∃ j,
          (f ⟨nonRootDfsAddress x.1 i, (PlaneTree.mem_vertices_iff _ _).mp
            (List.mem_of_mem_tail (nonRootDfsAddress_mem x.1 i))⟩).1 =
              nonRootDfsAddress y.1 j ∧ dist (x.2 i) (y.2 j) < ε := by
  rfl

private def pointedPlaneCloseBall (ε : ℝ) (y : PointedPlaneRep ℝ) :
    Set (PointedEdgeMarkedPlaneTree ℝ) := pointedPlaneMk '' {x | PointedPlaneRepClose ε x y}

private theorem isOpen_pointedPlaneCloseBall (ε : ℝ) (y : PointedPlaneRep ℝ) :
    IsOpen (pointedPlaneCloseBall ε y) := by
  apply isOpenMap_pointedPlaneMk
  rw [isOpen_sigma_iff]
  intro t
  let D := {f : t.Vertex ≃ y.1.Vertex // IsRootedPlaneTreeIso f}
  have hset : (Sigma.mk t ⁻¹' {x | PointedPlaneRepClose ε x y}) = ⋃ f : D,
      {z | ∀ i, dist (z i) (y.2 (pointedPlaneIsoIndex f.1 f.2 i)) < ε} := by
    ext z
    constructor
    · rintro ⟨f, hf, hclose⟩
      refine Set.mem_iUnion.mpr ⟨⟨f, hf⟩, fun i => ?_⟩
      obtain ⟨j, hj, hd⟩ := hclose i
      rwa [nonRootDfsAddress_injective y.1
        ((nonRootDfsAddress_pointedPlaneIsoIndex f hf i).trans hj)]
    · intro hz
      obtain ⟨f, hz⟩ := Set.mem_iUnion.mp hz
      exact ⟨f.1, f.2, fun i => ⟨pointedPlaneIsoIndex f.1 f.2 i,
        (nonRootDfsAddress_pointedPlaneIsoIndex f.1 f.2 i).symm, hz i⟩⟩
  rw [hset]
  apply isOpen_iUnion
  intro f
  rw [show {z : Fin (t.size - 1) → ℝ |
      ∀ i, dist (z i) (y.2 (pointedPlaneIsoIndex f.1 f.2 i)) < ε} =
      ⋂ i, {z | dist (z i) (y.2 (pointedPlaneIsoIndex f.1 f.2 i)) < ε} by
    ext z
    simp]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const

private theorem pointedPlaneCloseBall_mem_nhds {ε : ℝ} (hε : 0 < ε)
    (y : PointedPlaneRep ℝ) : pointedPlaneCloseBall ε y ∈ 𝓝 (pointedPlaneMk y) := by
  apply (isOpen_pointedPlaneCloseBall ε y).mem_nhds
  refine ⟨y, ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun i => ⟨i, rfl, ?_⟩⟩, rfl⟩
  simpa using hε

private theorem pointedPlaneIsoIndex_injective {t s : PlaneTree} (f : t.Vertex ≃ s.Vertex)
    (hf : IsRootedPlaneTreeIso f) : Function.Injective (pointedPlaneIsoIndex f hf) := by
  intro i j hij
  apply nonRootDfsAddress_injective t
  have haddr := congrArg (nonRootDfsAddress s) hij
  rw [nonRootDfsAddress_pointedPlaneIsoIndex, nonRootDfsAddress_pointedPlaneIsoIndex] at haddr
  exact congrArg Subtype.val (f.injective (Subtype.ext haddr))

private theorem exists_pointedPlaneCloseBall_subset {U : Set (PointedEdgeMarkedPlaneTree ℝ)}
    (hU : IsOpen U) {y : PointedPlaneRep ℝ} (hy : pointedPlaneMk y ∈ U) :
    ∃ ε > 0, pointedPlaneCloseBall ε y ⊆ U := by
  have hy' : y ∈ pointedPlaneMk ⁻¹' U := hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    ((isOpen_sigma_iff.mp (hU.preimage continuous_quot_mk)) y.1) y.2 hy'
  refine ⟨ε, hε, ?_⟩
  rintro _ ⟨x, ⟨f, hf, hclose⟩, rfl⟩
  have hf' : IsRootedPlaneTreeIso f.symm := by
    refine ⟨?_, ?_⟩
    · exact (f.symm_apply_eq.mpr hf.1.symm)
    · intro u v
      simpa only [f.apply_symm_apply] using (hf.2 (f.symm u) (f.symm v)).symm
  let e : Fin (x.1.size - 1) ≃ Fin (y.1.size - 1) := {
    toFun := pointedPlaneIsoIndex f hf
    invFun := pointedPlaneIsoIndex f.symm hf'
    left_inv := fun i => nonRootDfsAddress_injective x.1 (by
      rw [nonRootDfsAddress_pointedPlaneIsoIndex]
      have hv : pointedPlaneNonRootVertex
          (⟨y.1, fun _ => ()⟩ : PointedPlaneRep Unit) (pointedPlaneIsoIndex f hf i) =
          f (pointedPlaneNonRootVertex (⟨x.1, fun _ => ()⟩ : PointedPlaneRep Unit) i) :=
        Subtype.ext (nonRootDfsAddress_pointedPlaneIsoIndex f hf i)
      rw [hv, f.symm_apply_apply]
      rfl)
    right_inv := fun j => nonRootDfsAddress_injective y.1 (by
      rw [nonRootDfsAddress_pointedPlaneIsoIndex]
      have hv : pointedPlaneNonRootVertex
          (⟨x.1, fun _ => ()⟩ : PointedPlaneRep Unit) (pointedPlaneIsoIndex f.symm hf' j) =
          f.symm (pointedPlaneNonRootVertex (⟨y.1, fun _ => ()⟩ : PointedPlaneRep Unit) j) :=
        Subtype.ext (nonRootDfsAddress_pointedPlaneIsoIndex f.symm hf' j)
      rw [hv, f.apply_symm_apply]
      rfl) }
  let z : PointedPlaneRep ℝ := ⟨y.1, fun j => x.2 (e.symm j)⟩
  have hz : z ∈ pointedPlaneMk ⁻¹' U := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    obtain ⟨i, hi⟩ := e.surjective j
    subst j
    obtain ⟨j', hj, hd⟩ := hclose i
    rw [e.symm_apply_apply, show e i = pointedPlaneIsoIndex f hf i from rfl,
      nonRootDfsAddress_injective y.1
        ((nonRootDfsAddress_pointedPlaneIsoIndex f hf i).trans hj)]
    exact hd
  have hxz : pointedPlaneMk x = pointedPlaneMk z := by
    apply (pointedPlaneMk_eq_iff _ _).mpr
    refine ⟨f, hf, fun i => ⟨e i, (nonRootDfsAddress_pointedPlaneIsoIndex f hf i).symm, ?_⟩⟩
    exact congrArg x.2 (e.symm_apply_apply i).symm
  rwa [hxz]

/-- Local convergence in a finite pointed ball is exactly eventual unmarked isomorphism together
with convergence of matched real label vectors. This formulation permits unequal labels at every
finite stage. -/
theorem tendsto_pointedPlaneMk_iff {ι : Type*} {l : Filter ι}
    {q : ι → PointedEdgeMarkedPlaneTree ℝ} (y : PointedPlaneRep ℝ) :
    Tendsto q l (𝓝 (pointedPlaneMk y)) ↔
      ∀ ε > 0, ∀ᶠ n in l, ∃ x, q n = pointedPlaneMk x ∧ PointedPlaneRepClose ε x y := by
  constructor
  · intro h ε hε
    filter_upwards [h (pointedPlaneCloseBall_mem_nhds hε y)] with n hn
    obtain ⟨x, hx, heq⟩ := hn
    exact ⟨x, heq.symm, hx⟩
  · intro h U hU
    change ∀ᶠ n in l, q n ∈ U
    obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.mp hU
    obtain ⟨ε, hε, hsub⟩ := exists_pointedPlaneCloseBall_subset hV hyV
    filter_upwards [h ε hε] with n hn
    obtain ⟨x, heq, hx⟩ := hn
    apply hVU
    rw [heq]
    exact hsub ⟨x, hx, rfl⟩

/-- The real pointed quotient projection identifies its topology with the finite-ball topology. -/
theorem isQuotientMap_pointedShape :
    Topology.IsQuotientMap (pointedShape : EdgeMarkedTree ℝ → PointedEdgeMarkedTree ℝ) :=
  pointed_isQuotientMap_of_truncate pointedShape pointedTruncate pointedPlaneMk rfl
    Quotient.mk_surjective continuous_pointedShape pointedShape_eq_iff (fun _ _ => rfl)
    pointedPlaneMk_eq_iff fun _ hε y => pointedPlaneCloseBall_mem_nhds hε y

/-- Local convergence of pointed marked trees is equivalent to convergence of every finite ball. -/
theorem tendsto_pointed_iff {α : Type*} [TopologicalSpace α] {ι : Type*} {l : Filter ι}
    {q : ι → PointedEdgeMarkedTree α} (y : PointedEdgeMarkedTree α) :
    Tendsto q l (𝓝 y) ↔
      ∀ k, Tendsto (fun n => pointedTruncate k (q n)) l (𝓝 (pointedTruncate k y)) := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf,
    Filter.tendsto_comap_iff, Function.comp_def]

/-- Equality of all finite balls is a combinatorial extensionality principle, independent of
topology. Hausdorff separation follows from the following `pointedT2Space` instance when marks are
Hausdorff. -/
theorem pointed_eq_of_forall_pointedTruncate_eq {α : Type*}
    {x y : PointedEdgeMarkedTree α}
    (h : ∀ k, pointedTruncate k x = pointedTruncate k y) : x = y := by
  refine Quotient.inductionOn₂ x y ?_ h
  intro a b hab
  apply (pointedShape_eq_iff _ _).mpr
  apply pointed_exists_iso_of_forall_truncate a b
  intro k
  exact (pointedPlaneShape_eq_iff _ _).mp (hab k)

/-- The pointed local topology is Hausdorff when the mark topology is Hausdorff. -/
instance pointedT2Space (α : Type*) [TopologicalSpace α] [T2Space α] :
    T2Space (PointedEdgeMarkedTree α) where
  t2 x y hne := by
    have hd : ∃ k, pointedTruncate k x ≠ pointedTruncate k y := by
      by_contra! hall
      exact hne (pointed_eq_of_forall_pointedTruncate_eq hall)
    obtain ⟨k, hk⟩ := hd
    exact separated_by_continuous (continuous_pointedTruncate k) hk

/-- Pointed locally finite shapes inherit second countability from their mark space. -/
instance pointedSecondCountableTopology (α : Type*) [TopologicalSpace α]
    [SecondCountableTopology α] :
    SecondCountableTopology (PointedEdgeMarkedTree α) := by
  exact TopologicalSpace.secondCountableTopology_iInf fun _ =>
    TopologicalSpace.secondCountableTopology_induced _ _ _

/-- Scale every raw real mark by the same factor, including root and absent-address junk marks. -/
def scaleMarks (c : ℝ) (x : EdgeMarkedTree ℝ) : EdgeMarkedTree ℝ :=
  (x.1, fun u => c * x.2 u)

/-- Scaling raw coordinates by any real factor respects marked isomorphism; only genuine
coordinates survive in the quotient. -/
private theorem pointedMarkedIso_scale (c : ℝ) {x y : EdgeMarkedTree ℝ}
    (h : PointedMarkedIso x y) : PointedMarkedIso (scaleMarks c x) (scaleMarks c y) := by
  obtain ⟨f, hf, hmarks⟩ := h
  exact ⟨f, hf, fun u hu hne => congrArg (c * ·) (hmarks u hu hne)⟩

/-- Multiply every genuine real edge mark by any real `c`. Tree distances and vertices are
unchanged; root and absent raw values remain unobserved junk. -/
def pointedScale (c : ℝ) : PointedEdgeMarkedTree ℝ → PointedEdgeMarkedTree ℝ :=
  Quotient.lift (fun x => pointedShape (scaleMarks c x)) (by
    intro x y h
    exact (pointedShape_eq_iff _ _).mpr (pointedMarkedIso_scale c h))

/-- Scaling finite genuine-edge vectors respects rooted marked isomorphism. -/
private theorem pointedPlaneRepIso_scale (c : ℝ) {x y : PointedPlaneRep ℝ}
    (h : PointedPlaneRepIso x y) :
    PointedPlaneRepIso ⟨x.1, fun i => c * x.2 i⟩ ⟨y.1, fun i => c * y.2 i⟩ := by
  obtain ⟨f, hf, hmarks⟩ := h
  refine ⟨f, hf, ?_⟩
  intro i
  obtain ⟨j, hjaddr, hjmark⟩ := hmarks i
  exact ⟨j, hjaddr, congrArg (c * ·) hjmark⟩

/-- Multiply every genuine edge mark in a finite pointed ball by any real factor. -/
def pointedPlaneScale (c : ℝ) :
    PointedEdgeMarkedPlaneTree ℝ → PointedEdgeMarkedPlaneTree ℝ :=
  Quotient.lift (fun x => pointedPlaneMk ⟨x.1, fun i => c * x.2 i⟩) (by
    intro x y h
    exact Quotient.sound (pointedPlaneRepIso_scale c h))

/-- Finite scaling computes directly on a normalized representative. -/
@[simp] theorem pointedPlaneScale_mk (c : ℝ) (x : PointedPlaneRep ℝ) :
    pointedPlaneScale c (pointedPlaneMk x) =
      pointedPlaneMk ⟨x.1, fun i => c * x.2 i⟩ := by rfl

/-- Every real scaling factor fixes the edge-free singleton. -/
@[simp] theorem pointedPlaneScale_singleton (c : ℝ) :
    pointedPlaneScale c (pointedPlaneSingleton ℝ) = pointedPlaneSingleton ℝ := by
  apply (pointedPlaneMk_eq_iff _ _).mpr
  exact ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun i => Fin.elim0 i⟩

/-- Mark scaling by any real factor commutes with taking the pointed shape. -/
theorem pointedShape_scale (c : ℝ) (x : EdgeMarkedTree ℝ) :
    pointedShape (scaleMarks c x) = pointedScale c (pointedShape x) := by
  rfl

/-- Mark scaling by any real factor commutes with every finite-ball truncation. -/
@[simp] theorem pointedTruncate_pointedScale (c : ℝ) (k : ℕ)
    (q : PointedEdgeMarkedTree ℝ) :
    pointedTruncate k (pointedScale c q) = pointedPlaneScale c (pointedTruncate k q) := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

/-- Real mark scaling by any factor is continuous on finite pointed balls. -/
theorem continuous_pointedPlaneScale (c : ℝ) : Continuous (pointedPlaneScale c) := by
  apply continuous_quot_lift
  apply continuous_sigma_iff.mpr
  intro t
  change Continuous (fun a : Fin (t.size - 1) → ℝ =>
    pointedPlaneMk ⟨t, fun i => c * a i⟩)
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)))

/-- Real mark scaling by any factor is continuous on pointed locally finite trees. In particular
this includes the positive factors `1 / (n+1)` used by the source proposition. -/
theorem continuous_pointedScale (c : ℝ) : Continuous (pointedScale c) := by
  rw [continuous_iInf_rng]
  intro k
  apply continuous_induced_rng.mpr
  change Continuous (pointedTruncate k ∘ pointedScale c)
  have hfun : pointedTruncate k ∘ pointedScale c =
      pointedPlaneScale c ∘ pointedTruncate k := by
    funext q
    exact pointedTruncate_pointedScale c k q
  rw [hfun]
  exact (continuous_pointedPlaneScale c).comp (continuous_pointedTruncate k)

/-- Raw genuine labels are pairwise distinct: only present non-root addresses are compared. -/
def GenuineLabelsDistinct {α : Type*} (x : EdgeMarkedTree α) : Prop :=
  ∀ u v, u ≠ [] → v ≠ [] → Present x.1 u → Present x.1 v → u ≠ v → x.2 u ≠ x.2 v

/-- Genuine-label distinctness pushes forward along a rooted mark-transporting isomorphism. -/
private theorem genuineLabelsDistinct_mono {α : Type*} {x y : EdgeMarkedTree α}
    (h : PointedMarkedIso x y) : GenuineLabelsDistinct x → GenuineLabelsDistinct y := by
  obtain ⟨f, hf, hmarks⟩ := h
  intro hx v₁ v₂ hv₁ne hv₂ne hv₁ hv₂ hvne
  let u₁ := f.symm (⟨v₁, hv₁⟩ : {u : Address // Present y.1 u})
  let u₂ := f.symm (⟨v₂, hv₂⟩ : {u : Address // Present y.1 u})
  have hu₁ne : u₁.1 ≠ [] := by
    intro hnil
    have heq : u₁ = ⟨[], present_nil x.1⟩ := Subtype.ext hnil
    have heq' : (⟨v₁, hv₁⟩ : {u : Address // Present y.1 u}) =
        ⟨[], present_nil y.1⟩ := by
      calc
        ⟨v₁, hv₁⟩ = f u₁ := (f.apply_symm_apply _).symm
        _ = f ⟨[], present_nil x.1⟩ := congrArg f heq
        _ = ⟨[], present_nil y.1⟩ := hf.1
    exact hv₁ne (congrArg Subtype.val heq')
  have hu₂ne : u₂.1 ≠ [] := by
    intro hnil
    have heq : u₂ = ⟨[], present_nil x.1⟩ := Subtype.ext hnil
    have heq' : (⟨v₂, hv₂⟩ : {u : Address // Present y.1 u}) =
        ⟨[], present_nil y.1⟩ := by
      calc
        ⟨v₂, hv₂⟩ = f u₂ := (f.apply_symm_apply _).symm
        _ = f ⟨[], present_nil x.1⟩ := congrArg f heq
        _ = ⟨[], present_nil y.1⟩ := hf.1
    exact hv₂ne (congrArg Subtype.val heq')
  have hune : u₁.1 ≠ u₂.1 := by
    intro heq
    apply hvne
    have heq' : u₁ = u₂ := Subtype.ext heq
    have hfu := congrArg (fun u => (f u).1) heq'
    simpa only [u₁, u₂, f.apply_symm_apply] using hfu
  have hd := hx u₁.1 u₂.1 hu₁ne hu₂ne u₁.2 u₂.2 hune
  intro heq
  apply hd
  rw [hmarks u₁.1 u₁.2 hu₁ne, hmarks u₂.1 u₂.2 hu₂ne]
  simp only [u₁, u₂, f.apply_symm_apply, heq]

/-- Genuine-label distinctness is invariant under rooted mark-transporting isomorphism. -/
private theorem genuineLabelsDistinct_congr {α : Type*} {x y : EdgeMarkedTree α}
    (h : PointedMarkedIso x y) : GenuineLabelsDistinct x ↔ GenuineLabelsDistinct y := by
  exact ⟨genuineLabelsDistinct_mono h,
    genuineLabelsDistinct_mono ((pointedMarkedIso_equivalence α).symm h)⟩

/-- The representative-independent event that all genuine edge labels are pairwise distinct. -/
def pointedGenuineLabelsDistinct {α : Type*} : PointedEdgeMarkedTree α → Prop :=
  Quotient.lift GenuineLabelsDistinct (by
    intro x y h
    exact propext (genuineLabelsDistinct_congr h))

/-- Genuine-label distinctness computes on every raw representative. -/
@[simp] theorem pointedGenuineLabelsDistinct_shape {α : Type*} (x : EdgeMarkedTree α) :
    pointedGenuineLabelsDistinct (pointedShape x) = GenuineLabelsDistinct x := by
  rfl

end BGW.Spine

end
