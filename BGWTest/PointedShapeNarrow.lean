/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.ShapeLocalLimit
import BGW.Tree.VertexFinite
import BGW.Spine.PointedShapeDistinctAux

/-! Executable asymmetric fixtures, concrete rank checks, and whole-space weak-limit consumers. -/

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval BoundedContinuousFunction

namespace BGW.Spine

example (α : Type*) (q : PointedEdgeMarkedTree α) :
    pointedTruncate 0 q = pointedPlaneSingleton α := pointedTruncate_zero q

example (c : ℝ) : pointedPlaneScale c (pointedPlaneSingleton ℝ) =
    pointedPlaneSingleton ℝ := pointedPlaneScale_singleton c

example : scaledUniformEdgeOrderPoissonShapeLaw 0 =
    ⟨Measure.dirac (pointedShape (LocallyFinite.leaf, fun _ => (0 : ℝ))), inferInstance⟩ :=
  scaledUniformEdgeOrderPoissonShapeLaw_zero

example {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure Tree}
    {Q : ProbabilityMeasure Tree} (h : Tendsto P l (𝓝 Q)) :
    Tendsto (fun i => pointedUnitIidEdgeMarkLaw (P i)) l
      (𝓝 (pointedUnitIidEdgeMarkLaw Q)) := tendsto_shape_unitIidEdgeMarks h

example (α : Type*) (ℓ : PlaneEdgeMarks α) (v : List ℕ) :
    (fun u => ℓ (u.map Nat.pred)) (PlaneTree.positiveAddress v) = ℓ v :=
  map_pred_positiveAddress ℓ v

example {q : ℕ → PointedEdgeMarkedPlaneTree ℝ} {y : PointedPlaneRep ℝ}
    (h : Tendsto q atTop (𝓝 (pointedPlaneMk y))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ x, q n = pointedPlaneMk x ∧ PointedPlaneRepClose ε x y :=
  (tendsto_pointedPlaneMk_iff y).mp h

example (P : ProbabilityMeasure Tree) :
    ∀ᵐ q ∂(pointedUnitIidEdgeMarkLaw P).toMeasure, pointedGenuineLabelsDistinct q :=
  ae_genuineLabelsDistinct_pointedUnitIidEdgeMarkLaw P

example (n : ℕ) : ∀ᵐ q ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure,
    pointedGenuineLabelsDistinct q :=
  ae_genuineLabelsDistinct_scaledUniformEdgeOrderPoissonShapeLaw n

example : MeasurableSet pointedOneEdgeCylinder := measurableSet_pointedOneEdgeCylinder

example : (scaledUniformEdgeOrderPoissonShapeLaw 1).toMeasure pointedOneEdgeCylinder = 1 :=
  scaledUniformEdgeOrderPoissonShapeLaw_oneEdgeCylinder_sizeTwo


example : (poissonOnePointedUnitIidEdgeMarkLaw.toMeasure pointedOneEdgeCylinder).toReal =
    Real.exp (-1) / 2 := poissonOnePointedUnitIidEdgeMarkLaw_oneEdgeCylinder

example : Tendsto (fun n => (scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure
    pointedOneEdgeCylinder) atTop
      (𝓝 (poissonOnePointedUnitIidEdgeMarkLaw.toMeasure pointedOneEdgeCylinder)) :=
  tendsto_poisson_one_oneEdgeCylinder

example {α : Type*} {x y : PointedEdgeMarkedTree α}
    (h : ∀ k, pointedTruncate k x = pointedTruncate k y) : x = y :=
  pointed_eq_of_forall_pointedTruncate_eq h

example (α : Type*) [TopologicalSpace α] [T2Space α] :
    T2Space (PointedEdgeMarkedTree α) := inferInstance

example : Topology.IsQuotientMap
    (pointedShape : EdgeMarkedTree ℝ → PointedEdgeMarkedTree ℝ) := isQuotientMap_pointedShape

example (U : Set (PointedEdgeMarkedTree ℝ)) (hU : IsOpen (pointedShape ⁻¹' U)) : IsOpen U :=
  isQuotientMap_pointedShape.isOpen_preimage.mp hU

/-- Only the one-vertex plane tree is isomorphic to the singleton. -/
private theorem eq_leaf_of_mk_eq_singleton {t : PlaneTree} {z : Fin (t.size - 1) → ℝ}
    (h : pointedPlaneMk ⟨t, z⟩ = pointedPlaneSingleton ℝ) : t = PlaneTree.leaf := by
  obtain ⟨f, -, -⟩ := (pointedPlaneMk_eq_iff _ _).mp h
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      exfalso
      have hleaf : ∀ v : PlaneTree.leaf.Vertex, v.1 = [] := by
        rintro ⟨v, s', hv⟩
        cases v with
        | nil => rfl
        | cons i v => simp [PlaneTree.leaf] at hv
      have h0 : (PlaneTree.node (s :: ss)).IsVertex [0] :=
        (PlaneTree.isVertex_singleton_iff _ 0).mpr (by simp [PlaneTree.rootDegree])
      have heq : f ⟨[0], h0⟩ = f ⟨[], PlaneTree.isVertex_nil _⟩ :=
        Subtype.ext ((hleaf _).trans (hleaf _).symm)
      have := congrArg Subtype.val (f.injective heq)
      simp at this

/-- Every representative over the one-vertex plane tree is the singleton. -/
private theorem mk_eq_singleton_of_eq_leaf {t : PlaneTree} (z : Fin (t.size - 1) → ℝ)
    (ht : t = PlaneTree.leaf) : pointedPlaneMk ⟨t, z⟩ = pointedPlaneSingleton ℝ := by
  subst ht
  change pointedPlaneMk ⟨PlaneTree.leaf, z⟩ = pointedPlaneMk ⟨PlaneTree.leaf, Fin.elim0⟩
  congr 2
  funext i
  exact absurd i.2 (by simp [PlaneTree.leaf])

/-- The singleton finite ball is an open point of the finite quotient. -/
private theorem isOpen_singleton_pointedPlaneSingleton :
    IsOpen ({pointedPlaneSingleton ℝ} : Set (PointedEdgeMarkedPlaneTree ℝ)) := by
  have he : ({pointedPlaneSingleton ℝ} : Set (PointedEdgeMarkedPlaneTree ℝ)) =
      pointedPlaneMk '' (Sigma.mk PlaneTree.leaf '' Set.univ) := by
    ext q
    constructor
    · rintro rfl
      exact ⟨⟨PlaneTree.leaf, Fin.elim0⟩, ⟨Fin.elim0, trivial, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩
      exact mk_eq_singleton_of_eq_leaf z rfl
  rw [he]
  exact pointedPlaneMk_isOpenMap _
    (@isOpenMap_sigmaMk PlaneTree (fun t => (Fin (t.size - 1) → ℝ)) (fun _ => inferInstance)
      PlaneTree.leaf Set.univ isOpen_univ)

/-- The plane tree with one edge, used by the continuous one-edge label test. -/
private def narrowOneEdgeTree : PlaneTree := PlaneTree.node [PlaneTree.leaf]

private theorem narrowSizeOne (t : PlaneTree) : t.size = 1 ↔ t = PlaneTree.leaf := by
  cases t using PlaneTree.casesOn with
  | node ts =>
    induction ts with
    | nil => simp [PlaneTree.leaf]
    | cons t ts ih =>
      have ht := t.size_pos
      simp [PlaneTree.size_node, PlaneTree.leaf]
      omega

private theorem narrowSizeTwo (t : PlaneTree) : t.size = 2 ↔ t = narrowOneEdgeTree := by
  constructor
  · cases t with
    | node ts =>
      cases ts with
      | nil => simp [PlaneTree.size_node]
      | cons s ss =>
        cases ss with
        | nil =>
          intro h
          have hs : s.size = 1 := by
            simp [PlaneTree.size_node] at h
            omega
          rw [(narrowSizeOne s).mp hs]
          rfl
        | cons r rs =>
          have hs := s.size_pos
          have hr := r.size_pos
          simp [PlaneTree.size_node]
          omega
  · rintro rfl
    simp [narrowOneEdgeTree, PlaneTree.size_node, PlaneTree.leaf]

private theorem narrow_size_eq_of_vertexEquiv {t s : PlaneTree} (f : t.Vertex ≃ s.Vertex) :
    t.size = s.size := by
  rw [← BGW.ContinuumTrees.FiniteTree.card_vertex t,
    ← BGW.ContinuumTrees.FiniteTree.card_vertex s]
  exact Fintype.card_congr f

/-- The sole genuine label on the one-edge fibre, clamped to `[0,1]`, and zero elsewhere. -/
private noncomputable def narrowOneEdgeLabelRaw (x : PointedPlaneRep ℝ) : ℝ :=
  open scoped Classical in
  if h : x.1 = narrowOneEdgeTree then
    max 0 (min 1 (x.2 (Fin.cast (by rw [h]) ⟨0, by simp [narrowOneEdgeTree]⟩)))
  else 0

private theorem narrowOneEdgeLabelRaw_respects (x y : PointedPlaneRep ℝ)
    (h : PointedPlaneRepIso x y) : narrowOneEdgeLabelRaw x = narrowOneEdgeLabelRaw y := by
  classical
  obtain ⟨f, hf, hmarks⟩ := h
  have hsize : x.1.size = y.1.size := narrow_size_eq_of_vertexEquiv f
  rcases x with ⟨t, x⟩
  rcases y with ⟨s, y⟩
  by_cases ht : t = narrowOneEdgeTree
  · subst t
    have hs : s = narrowOneEdgeTree := by
      apply (narrowSizeTwo s).mp
      rw [← hsize]
      simp [narrowOneEdgeTree, PlaneTree.size_node, PlaneTree.leaf]
    subst s
    obtain ⟨j, hjaddr, hj⟩ := hmarks ⟨0, by simp [narrowOneEdgeTree]⟩
    have hj0 : j = ⟨0, by simp [narrowOneEdgeTree]⟩ := by
      apply Fin.ext
      have hjlt := j.isLt
      simp [narrowOneEdgeTree, PlaneTree.size_node, PlaneTree.leaf] at hjlt ⊢
      omega
    subst j
    simpa [narrowOneEdgeLabelRaw] using congrArg (fun a : ℝ => max 0 (min 1 a)) hj
  · have hs : s ≠ narrowOneEdgeTree := by
      intro hs
      apply ht
      apply (narrowSizeTwo t).mp
      calc
        t.size = s.size := hsize
        _ = 2 := by simp [hs, narrowOneEdgeTree, PlaneTree.size_node, PlaneTree.leaf]
    simp [narrowOneEdgeLabelRaw, ht, hs]

private noncomputable def narrowOneEdgeLabelFinite :
    PointedEdgeMarkedPlaneTree ℝ → ℝ :=
  Quotient.lift narrowOneEdgeLabelRaw narrowOneEdgeLabelRaw_respects

private theorem continuous_narrowOneEdgeLabelFinite : Continuous narrowOneEdgeLabelFinite := by
  classical
  apply continuous_quot_lift
  rw [continuous_sigma_iff]
  change ∀ t : PlaneTree, Continuous
    (fun z : Fin (t.size - 1) → ℝ => narrowOneEdgeLabelRaw ⟨t, z⟩)
  intro t
  by_cases ht : t = narrowOneEdgeTree
  · subst t
    simpa [narrowOneEdgeLabelRaw] using
      continuous_const.max (continuous_const.min
        (continuous_apply
        (⟨0, by simp [narrowOneEdgeTree]⟩ : Fin (narrowOneEdgeTree.size - 1))))
  · have hz : (fun z : Fin (t.size - 1) → ℝ => narrowOneEdgeLabelRaw ⟨t, z⟩) =
        fun _ => 0 := by
      funext z
      simp [narrowOneEdgeLabelRaw, ht]
    rw [hz]
    exact continuous_const

private theorem narrowOneEdgeLabelRaw_mem (x : PointedPlaneRep ℝ) :
    narrowOneEdgeLabelRaw x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold narrowOneEdgeLabelRaw
  split_ifs
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · norm_num

/-- A bounded continuous scalar observable of a finite pointed shape. -/
private noncomputable def narrowOneEdgeFiniteTest : PointedEdgeMarkedPlaneTree ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨narrowOneEdgeLabelFinite, continuous_narrowOneEdgeLabelFinite⟩ 1 (by
      intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro x y
      change dist (narrowOneEdgeLabelRaw x) (narrowOneEdgeLabelRaw y) ≤ 1
      have hx := narrowOneEdgeLabelRaw_mem x
      have hy := narrowOneEdgeLabelRaw_mem y
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

/-- The clamped sole one-edge label, extended by zero and composed with the radius-one ball. -/
private noncomputable def narrowOneEdgeTest : PointedEdgeMarkedTree ℝ →ᵇ ℝ :=
  narrowOneEdgeFiniteTest.compContinuous ⟨pointedTruncate 1, continuous_pointedTruncate 1⟩

example (a : ℝ) :
    narrowOneEdgeFiniteTest (pointedPlaneMk ⟨narrowOneEdgeTree, fun _ => a⟩) =
      max 0 (min 1 a) := by
  change narrowOneEdgeLabelRaw ⟨narrowOneEdgeTree, fun _ => a⟩ = _
  simp [narrowOneEdgeLabelRaw]

example : narrowOneEdgeFiniteTest (pointedPlaneSingleton ℝ) = 0 := by
  have hne : PlaneTree.leaf ≠ narrowOneEdgeTree := by
    intro h
    have hd := congrArg PlaneTree.rootDegree h
    simp [narrowOneEdgeTree, PlaneTree.rootDegree, PlaneTree.leaf] at hd
  change narrowOneEdgeLabelRaw ⟨PlaneTree.leaf, Fin.elim0⟩ = 0
  simp [narrowOneEdgeLabelRaw, hne]

/-- The radius-one ball being the isolated root is a clopen event. -/
private theorem isClopen_isolatedRoot :
    IsClopen {q : PointedEdgeMarkedTree ℝ | pointedTruncate 1 q = pointedPlaneSingleton ℝ} :=
  ⟨isClosed_singleton.preimage (continuous_pointedTruncate 1),
    isOpen_singleton_pointedPlaneSingleton.preimage (continuous_pointedTruncate 1)⟩

/-- A nonconstant bounded continuous function of the radius-one ball: the root is isolated. -/
private noncomputable def isolatedRootTest : PointedEdgeMarkedTree ℝ →ᵇ ℝ :=
  open scoped Classical in
  BoundedContinuousFunction.mkOfBound
    ⟨fun q => if pointedTruncate 1 q = pointedPlaneSingleton ℝ then 1 else 0,
      continuous_const.if (fun a ha => by simp [isClopen_isolatedRoot.frontier_eq] at ha)
        continuous_const⟩ 1 (by
      intro x y
      dsimp only [ContinuousMap.coe_mk]
      split_ifs <;> norm_num)

/-- The test equals one on the one-vertex tree. -/
example : isolatedRootTest (pointedShape (LocallyFinite.leaf, fun _ => (0 : ℝ))) = 1 := by
  classical
  change (if pointedTruncate 1 (pointedShape (LocallyFinite.leaf, fun _ => (0 : ℝ))) =
    pointedPlaneSingleton ℝ then (1 : ℝ) else 0) = 1
  rw [ite_eq_left]
  change pointedPlaneMk ⟨truncate 1 LocallyFinite.leaf, _⟩ = _
  have htr : truncate 1 LocallyFinite.leaf = PlaneTree.leaf := by
    simp [truncate, PlaneTree.leaf]
  exact mk_eq_singleton_of_eq_leaf _ htr

/-- The test equals zero once the root has a child. -/
example (x : EdgeMarkedTree ℝ) (hx : LocallyFinite.degree x.1 = 1) :
    isolatedRootTest (pointedShape x) = 0 := by
  classical
  change (if pointedTruncate 1 (pointedShape x) = pointedPlaneSingleton ℝ then (1 : ℝ)
    else 0) = 0
  rw [ite_eq_right]
  intro h
  have hleaf := eq_leaf_of_mk_eq_singleton h
  have hd := congrArg PlaneTree.rootDegree hleaf
  simp [truncate, PlaneTree.rootDegree, PlaneTree.leaf, hx] at hd

/-- The whole-space weak limit applied to the nonconstant radius-one test. -/
example : Tendsto (fun n => ∫ q, isolatedRootTest q
    ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure) atTop
      (𝓝 (∫ q, isolatedRootTest q ∂poissonOnePointedUnitIidEdgeMarkLaw.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    tendsto_shape_uniformEdgeOrder_poisson_one isolatedRootTest

private def narrowLabelTree : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.node [PlaneTree.leaf]]

private noncomputable def narrowLabelSeq (n : ℕ) : Fin (narrowLabelTree.size - 1) → ℝ :=
  ![0, 1 / (n + 1), 2]

private noncomputable def narrowLabelLimit : Fin (narrowLabelTree.size - 1) → ℝ := ![0, 0, 2]

private theorem tendsto_narrowLabelSeq : Tendsto narrowLabelSeq atTop (𝓝 narrowLabelLimit) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)
    exact tendsto_const_nhds
  · change Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · change Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)
    exact tendsto_const_nhds

private theorem narrowPlaneRepClose_of_dist {ε : ℝ} {t : PlaneTree}
    {x y : Fin (t.size - 1) → ℝ} (h : ∀ i, dist (x i) (y i) < ε) :
    PointedPlaneRepClose ε ⟨t, x⟩ ⟨t, y⟩ := by
  refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun i => ⟨i, rfl, h i⟩⟩

/-- Concrete labels `(0, 1 / (n+1), 2)` converge with identity rooted matchings. -/
example : Tendsto (fun n => pointedPlaneMk ⟨narrowLabelTree, narrowLabelSeq n⟩) atTop
    (𝓝 (pointedPlaneMk ⟨narrowLabelTree, narrowLabelLimit⟩)) := by
  apply (tendsto_pointedPlaneMk_iff _).mpr
  intro ε hε
  have hev := tendsto_narrowLabelSeq.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hev] with n hn
  rw [dist_pi_lt_iff hε] at hn
  exact ⟨⟨narrowLabelTree, narrowLabelSeq n⟩, rfl, narrowPlaneRepClose_of_dist hn⟩

/-- The convergence criterion is vacuous on the empty genuine-edge vector. -/
example : Tendsto (fun _ : ℕ => pointedPlaneSingleton ℝ) atTop
    (𝓝 (pointedPlaneSingleton ℝ)) := by
  apply (tendsto_pointedPlaneMk_iff
    (⟨PlaneTree.leaf, Fin.elim0⟩ : PointedPlaneRep ℝ)).mpr
  intro ε hε
  filter_upwards [] with n
  refine ⟨⟨PlaneTree.leaf, Fin.elim0⟩, rfl, narrowPlaneRepClose_of_dist ?_⟩
  intro (i : Fin (PlaneTree.leaf.size - 1))
  exact Fin.elim0 i

/-- The singleton has no genuine edge, so its rank vector is empty. -/
example (π : Equiv.Perm (Fin (PlaneTree.leaf.size - 1))) :
    Function.Injective
      (planeEdgeMarkVector PlaneTree.leaf (uniformEdgeOrderMarks PlaneTree.leaf π)) := by
  intro i
  exact Fin.elim0 i

/-- On the concrete non-singleton asymmetric tree, every rank permutation has distinct labels. -/
example (π : Equiv.Perm (Fin (narrowLabelTree.size - 1))) :
    GenuineLabelsDistinct (narrowLabelTree.toLocallyFinite,
      fun u => uniformEdgeOrderMarks narrowLabelTree π (u.map Nat.pred)) :=
  genuineLabelsDistinct_uniformEdgeOrderMarks narrowLabelTree π

private noncomputable def narrowLeafTreeLaw : ProbabilityMeasure Tree :=
  ⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩

/-- A concrete nonconstant sequence: a leaf law at zero and the Poisson law thereafter. -/
private noncomputable def narrowUnderlyingTreeLaws (n : ℕ) : ProbabilityMeasure Tree :=
  if n = 0 then narrowLeafTreeLaw else poissonOneTreeLaw

private theorem tendsto_narrowUnderlyingTreeLaws :
    Tendsto narrowUnderlyingTreeLaws atTop (𝓝 poissonOneTreeLaw) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [narrowUnderlyingTreeLaws, Nat.ne_of_gt hn]

example : Tendsto (fun n => pointedUnitIidEdgeMarkLaw (narrowUnderlyingTreeLaws n)) atTop
    (𝓝 (pointedUnitIidEdgeMarkLaw poissonOneTreeLaw)) :=
  tendsto_shape_unitIidEdgeMarks tendsto_narrowUnderlyingTreeLaws

/-- The whole-space weak limit applied to the clamped one-edge label observable. -/
example : Tendsto (fun n => ∫ q, narrowOneEdgeTest q
    ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure) atTop
      (𝓝 (∫ q, narrowOneEdgeTest q ∂poissonOnePointedUnitIidEdgeMarkLaw.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    tendsto_shape_uniformEdgeOrder_poisson_one narrowOneEdgeTest

private def narrowSwappedTree : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf], PlaneTree.leaf]

private def narrowBranchSwapAddress (u : Address) : Address :=
  match u with
  | [] => []
  | [0] => [1]
  | [1] => [0]
  | [1, 0] => [0, 0]
  | [0, 0] => [1, 0]
  | _ => u

private theorem narrowAsymVertex_mem (u : narrowLabelTree.Vertex) :
    u.1 = [] ∨ u.1 = [0] ∨ u.1 = [1] ∨ u.1 = [1, 0] := by
  have hu := (PlaneTree.mem_vertices_iff _ _).mpr u.2
  simpa [narrowLabelTree, PlaneTree.vertices_node, PlaneTree.leaf] using hu

private theorem narrowSwappedVertex_mem (u : narrowSwappedTree.Vertex) :
    u.1 = [] ∨ u.1 = [0] ∨ u.1 = [0, 0] ∨ u.1 = [1] := by
  have hu := (PlaneTree.mem_vertices_iff _ _).mpr u.2
  simpa [narrowSwappedTree, PlaneTree.vertices_node, PlaneTree.leaf] using hu

private def narrowBranchSwapEquiv : narrowLabelTree.Vertex ≃ narrowSwappedTree.Vertex where
  toFun u := ⟨narrowBranchSwapAddress u.1, (PlaneTree.mem_vertices_iff _ _).mp (by
    rcases narrowAsymVertex_mem u with h | h | h | h <;>
      simp [narrowBranchSwapAddress, narrowSwappedTree, PlaneTree.vertices_node,
        PlaneTree.leaf, h])⟩
  invFun u := ⟨narrowBranchSwapAddress u.1, (PlaneTree.mem_vertices_iff _ _).mp (by
    rcases narrowSwappedVertex_mem u with h | h | h | h <;>
      simp [narrowBranchSwapAddress, narrowLabelTree, PlaneTree.vertices_node,
        PlaneTree.leaf, h])⟩
  left_inv u := by
    apply Subtype.ext
    rcases narrowAsymVertex_mem u with h | h | h | h <;>
      simp [narrowBranchSwapAddress, h]
  right_inv u := by
    apply Subtype.ext
    rcases narrowSwappedVertex_mem u with h | h | h | h <;>
      simp [narrowBranchSwapAddress, h]

private def narrowAsymRoot : narrowLabelTree.Vertex :=
  ⟨[], by simp [narrowLabelTree, PlaneTree.IsVertex]⟩
private def narrowAsymLeaf : narrowLabelTree.Vertex :=
  ⟨[0], by simp [narrowLabelTree, PlaneTree.IsVertex]⟩
private def narrowAsymChain : narrowLabelTree.Vertex :=
  ⟨[1], by simp [narrowLabelTree, PlaneTree.IsVertex]⟩
private def narrowAsymChainLeaf : narrowLabelTree.Vertex :=
  ⟨[1, 0], by simp [narrowLabelTree, PlaneTree.IsVertex]⟩

private theorem narrowAsymVertex_cases (u : narrowLabelTree.Vertex) :
    u = narrowAsymRoot ∨ u = narrowAsymLeaf ∨ u = narrowAsymChain ∨
      u = narrowAsymChainLeaf := by
  rcases narrowAsymVertex_mem u with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

@[simp] private theorem narrowBranchSwapEquiv_val (u : narrowLabelTree.Vertex) :
    (narrowBranchSwapEquiv u).1 = narrowBranchSwapAddress u.1 := rfl

private theorem narrowBranchSwapIso : IsRootedPlaneTreeIso narrowBranchSwapEquiv := by
  constructor
  · apply Subtype.ext
    rfl
  · intro u v
    rcases narrowAsymVertex_cases u with rfl | rfl | rfl | rfl <;>
      rcases narrowAsymVertex_cases v with rfl | rfl | rfl | rfl <;>
      rw [pointed_vertexGraph_adj_iff, pointed_vertexGraph_adj_iff,
        narrowBranchSwapEquiv_val] <;> decide

private noncomputable def narrowAsymRep : PointedPlaneRep ℝ := ⟨narrowLabelTree, ![1, 2, 3]⟩
private theorem narrowAsymRep_zero : narrowAsymRep.2 ⟨0, by decide⟩ = (1 : ℝ) := rfl
private theorem narrowAsymRep_one : narrowAsymRep.2 ⟨1, by decide⟩ = (2 : ℝ) := rfl
private theorem narrowAsymRep_two : narrowAsymRep.2 ⟨2, by decide⟩ = (3 : ℝ) := rfl


private noncomputable def narrowSwappedRep : PointedPlaneRep ℝ := ⟨narrowSwappedTree, ![2, 3, 1]⟩
private noncomputable def narrowLabelSwappedRep : PointedPlaneRep ℝ := ⟨narrowLabelTree, ![2, 1, 3]⟩
private theorem narrowLabelSwappedRep_zero :
    narrowLabelSwappedRep.2 (0 : Fin 3) = (2 : ℝ) := rfl
private theorem narrowLabelSwappedRep_one :
    narrowLabelSwappedRep.2 (1 : Fin 3) = (1 : ℝ) := rfl
private theorem narrowLabelSwappedRep_two :
    narrowLabelSwappedRep.2 (2 : Fin 3) = (3 : ℝ) := rfl



/-- Swapping the asymmetric branches together with their marks preserves the pointed shape. -/
example : pointedPlaneMk narrowAsymRep = pointedPlaneMk narrowSwappedRep := by
  apply (pointedPlaneMk_eq_iff _ _).mpr
  refine ⟨narrowBranchSwapEquiv, narrowBranchSwapIso, fun i => ?_⟩
  fin_cases i
  · exact ⟨⟨2, by decide⟩, by decide, by rfl⟩
  · exact ⟨⟨0, by decide⟩, by decide, by rfl⟩
  · exact ⟨⟨1, by decide⟩, by decide, by rfl⟩

/-- Exchanging the distinct incident labels without swapping the branches changes the shape. -/
example : pointedPlaneMk narrowAsymRep ≠ pointedPlaneMk narrowLabelSwappedRep := by
  intro heq
  obtain ⟨f, hf, hmarks⟩ := (pointedPlaneMk_eq_iff _ _).mp heq
  obtain ⟨j₀, ha₀, hm₀⟩ := hmarks ⟨0, by decide⟩
  obtain ⟨j₁, ha₁, hm₁⟩ := hmarks ⟨1, by decide⟩
  obtain ⟨j₂, ha₂, hm₂⟩ := hmarks ⟨2, by decide⟩
  have hj₀ : j₀ = ⟨1, by decide⟩ := by
    induction j₀ using Fin.cases with
    | zero => norm_num [narrowAsymRep_zero, narrowLabelSwappedRep_zero] at hm₀
    | succ j =>
      induction j using Fin.cases with
      | zero => apply Fin.ext; rfl
      | succ j =>
        induction j using Fin.cases with
        | zero => norm_num [narrowAsymRep_zero, narrowLabelSwappedRep_two] at hm₀
        | succ j => exact Fin.elim0 j
  have hj₁ : j₁ = ⟨0, by decide⟩ := by
    induction j₁ using Fin.cases with
    | zero => apply Fin.ext; rfl
    | succ j =>
      induction j using Fin.cases with
      | zero => norm_num [narrowAsymRep_one, narrowLabelSwappedRep_one] at hm₁
      | succ j =>
        induction j using Fin.cases with
        | zero => norm_num [narrowAsymRep_one, narrowLabelSwappedRep_two] at hm₁
        | succ j => exact Fin.elim0 j
  have hj₂ : j₂ = ⟨2, by decide⟩ := by
    induction j₂ using Fin.cases with
    | zero => norm_num [narrowAsymRep_two, narrowLabelSwappedRep_zero] at hm₂
    | succ j =>
      induction j using Fin.cases with
      | zero => norm_num [narrowAsymRep_two, narrowLabelSwappedRep_one] at hm₂
      | succ j =>
        induction j using Fin.cases with
        | zero => apply Fin.ext; rfl
        | succ j => exact Fin.elim0 j
  let u : narrowLabelTree.Vertex := ⟨[1], by simp [narrowLabelTree, PlaneTree.IsVertex]⟩
  let v : narrowLabelTree.Vertex := ⟨[1, 0], by simp [narrowLabelTree, PlaneTree.IsVertex]⟩
  subst j₁
  subst j₂
  have hui : pointedPlaneNonRootVertex narrowAsymRep ⟨1, by decide⟩ = u := by
    apply Subtype.ext
    decide
  have hvi : pointedPlaneNonRootVertex narrowAsymRep ⟨2, by decide⟩ = v := by
    apply Subtype.ext
    decide
  have hu : nonRootDfsAddress narrowLabelSwappedRep.1 ⟨0, by decide⟩ = [0] := by decide
  have hv : nonRootDfsAddress narrowLabelSwappedRep.1 ⟨2, by decide⟩ = [1, 0] := by decide
  have hfu : (f u).1 = [0] := by rwa [hui, hu] at ha₁
  have hfv : (f v).1 = [1, 0] := by rwa [hvi, hv] at ha₂
  have huv : narrowLabelTree.vertexGraph.Adj u v := by
    rw [pointed_vertexGraph_adj_iff]
    simp [u, v]
  have himage := (hf.2 u v).mp huv
  rw [pointed_vertexGraph_adj_iff] at himage
  simp [hfu, hfv] at himage

private def narrowTwoLeafTree : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private theorem narrowTwoLeafVertex_mem (u : narrowTwoLeafTree.Vertex) :
    u.1 = [] ∨ u.1 = [0] ∨ u.1 = [1] := by
  have hu := (PlaneTree.mem_vertices_iff _ _).mpr u.2
  simpa [narrowTwoLeafTree, PlaneTree.vertices_node, PlaneTree.leaf] using hu

private def narrowTwoLeafSwapEquiv : narrowTwoLeafTree.Vertex ≃ narrowTwoLeafTree.Vertex where
  toFun u := ⟨narrowBranchSwapAddress u.1, (PlaneTree.mem_vertices_iff _ _).mp (by
    rcases narrowTwoLeafVertex_mem u with h | h | h <;>
      simp [narrowBranchSwapAddress, narrowTwoLeafTree, PlaneTree.vertices_node,
        PlaneTree.leaf, h])⟩
  invFun u := ⟨narrowBranchSwapAddress u.1, (PlaneTree.mem_vertices_iff _ _).mp (by
    rcases narrowTwoLeafVertex_mem u with h | h | h <;>
      simp [narrowBranchSwapAddress, narrowTwoLeafTree, PlaneTree.vertices_node,
        PlaneTree.leaf, h])⟩
  left_inv u := by
    apply Subtype.ext
    rcases narrowTwoLeafVertex_mem u with h | h | h <;>
      simp [narrowBranchSwapAddress, h]
  right_inv u := by
    apply Subtype.ext
    rcases narrowTwoLeafVertex_mem u with h | h | h <;>
      simp [narrowBranchSwapAddress, h]

private def narrowTwoLeafRoot : narrowTwoLeafTree.Vertex :=
  ⟨[], by simp [narrowTwoLeafTree, PlaneTree.IsVertex]⟩
private def narrowTwoLeafZero : narrowTwoLeafTree.Vertex :=
  ⟨[0], by simp [narrowTwoLeafTree, PlaneTree.IsVertex]⟩
private def narrowTwoLeafOne : narrowTwoLeafTree.Vertex :=
  ⟨[1], by simp [narrowTwoLeafTree, PlaneTree.IsVertex]⟩

private theorem narrowTwoLeafVertex_cases (u : narrowTwoLeafTree.Vertex) :
    u = narrowTwoLeafRoot ∨ u = narrowTwoLeafZero ∨ u = narrowTwoLeafOne := by
  rcases narrowTwoLeafVertex_mem u with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

@[simp] private theorem narrowTwoLeafSwapEquiv_val (u : narrowTwoLeafTree.Vertex) :
    (narrowTwoLeafSwapEquiv u).1 = narrowBranchSwapAddress u.1 := rfl

private theorem narrowTwoLeafSwapIso : IsRootedPlaneTreeIso narrowTwoLeafSwapEquiv := by
  constructor
  · apply Subtype.ext
    rfl
  · intro u v
    rcases narrowTwoLeafVertex_cases u with rfl | rfl | rfl <;>
      rcases narrowTwoLeafVertex_cases v with rfl | rfl | rfl <;>
      rw [pointed_vertexGraph_adj_iff, pointed_vertexGraph_adj_iff,
        narrowTwoLeafSwapEquiv_val] <;> decide

/-- The radius-one leaf branches can still be swapped, exchanging their two incident labels. -/
example : pointedPlaneMk ⟨narrowTwoLeafTree, ![1, 2]⟩ =
    pointedPlaneMk ⟨narrowTwoLeafTree, ![2, 1]⟩ := by
  apply (pointedPlaneMk_eq_iff _ _).mpr
  refine ⟨narrowTwoLeafSwapEquiv, narrowTwoLeafSwapIso, fun i => ?_⟩
  fin_cases i
  · exact ⟨⟨1, by decide⟩, by decide, by rfl⟩
  · exact ⟨⟨0, by decide⟩, by decide, by rfl⟩

end BGW.Spine
