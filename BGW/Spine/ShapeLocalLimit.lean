/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.PointedShape
public import BGW.Spine.EdgeMarkLocalLimit
import BGW.Spine.PointedShapeDistinctAux
import BGW.Spine.ShapeLocalLimitAux
public import BGW.LocallyFinite.SizeConditioning
public import BGW.Spine.Construction
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Local limits of pointed marked shapes

Independent unit-interval marks and uniformly normalized edge ranks descend to pointed non-plane
shapes. Their laws are pushforwards through the continuous quotient projection, and the finite
rank kernel uses the existing size-conditioned Poisson source.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval BoundedContinuousFunction

namespace BGW.Spine

/-- The raw independent-mark pushforward used by `pointedUnitIidEdgeMarkLaw` is measurable. -/
private theorem measurable_pointedShape_unitIntervalCoe :
    Measurable (fun x : EdgeMarkedTree unitInterval =>
      pointedShape (x.1, fun u => (x.2 u : ℝ))) := by
  apply measurable_pointedShape.comp
  apply Measurable.prodMk measurable_fst
  exact measurable_pi_iff.mpr fun u =>
    measurable_subtype_coe.comp ((measurable_pi_iff.mp measurable_id u).comp measurable_snd)

/-- The target pointed law of independent real coercions of iid unit-interval marks. -/
def pointedUnitIidEdgeMarkLaw (P : ProbabilityMeasure Tree) :
    ProbabilityMeasure (PointedEdgeMarkedTree ℝ) :=
  (unitIidEdgeMarkedLaw P).map (fun x => pointedShape (x.1, fun u => (x.2 u : ℝ)))

/-- The independent-mark pointed construction is continuous in the underlying tree law. -/
theorem tendsto_shape_unitIidEdgeMarks {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure Tree} {Q : ProbabilityMeasure Tree}
    (h : Tendsto P l (𝓝 Q)) :
    Tendsto (fun i => pointedUnitIidEdgeMarkLaw (P i)) l
      (𝓝 (pointedUnitIidEdgeMarkLaw Q)) := by
  let F := fun x : EdgeMarkedTree unitInterval => pointedShape (x.1, fun u => (x.2 u : ℝ))
  have hF : Continuous F := by
    apply continuous_pointedShape.comp
    apply Continuous.prodMk continuous_fst
    exact continuous_pi fun u =>
      continuous_subtype_val.comp ((continuous_apply u).comp continuous_snd)
  have hprod : Tendsto (fun i => unitIidEdgeMarkedLaw (P i)) l
      (𝓝 (unitIidEdgeMarkedLaw Q)) := by
    change Tendsto (fun i => (P i).prod unitIidEdgeMarkLaw) l
      (𝓝 (Q.prod unitIidEdgeMarkLaw))
    have hp : Tendsto (fun i => (P i, unitIidEdgeMarkLaw)) l
        (𝓝 (Q, unitIidEdgeMarkLaw)) := h.prodMk_nhds tendsto_const_nhds
    have hc := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp hp
    simpa only [Function.comp_def, unitIidEdgeMarkedLaw] using hc
  exact (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hprod

/-- Under the pointed independent unit-mark law, all genuine labels are almost surely distinct,
almost surely jointly with any underlying tree law `P`. -/
theorem ae_genuineLabelsDistinct_pointedUnitIidEdgeMarkLaw (P : ProbabilityMeasure Tree) :
    ∀ᵐ q ∂(pointedUnitIidEdgeMarkLaw P).toMeasure, pointedGenuineLabelsDistinct q := by
  change ∀ᵐ q ∂Measure.map (fun x : EdgeMarkedTree unitInterval =>
    pointedShape (x.1, fun u => (x.2 u : ℝ))) (unitIidEdgeMarkedLaw P).toMeasure, _
  rw [MeasureTheory.ae_map_iff measurable_pointedShape_unitIntervalCoe.aemeasurable
    measurableSet_pointedGenuineLabelsDistinct]
  have h := (MeasureTheory.measurePreserving_snd
    (μ := P.toMeasure) (ν := unitIidEdgeMarkLaw.toMeasure)).quasiMeasurePreserving.ae
      ae_pairwise_ne_unitIidEdgeMarkLaw
  filter_upwards [h] with x hx u v hu hv huT hvT huv heq
  exact hx u v huv (Subtype.ext heq)

/-- The Poisson(1) Kesten tree law as a probability measure, using the existing mean calculation. -/
def poissonOneTreeLaw : ProbabilityMeasure Tree :=
  ⟨treeLaw (poissonMeasure 1)
    (by simp [offspringMean_poisson_one])
    (by simp [offspringMean_poisson_one]), inferInstance⟩

/-- The pointed iid real-unit-mark law on the Poisson(1) Kesten tree. -/
def poissonOnePointedUnitIidEdgeMarkLaw : ProbabilityMeasure (PointedEdgeMarkedTree ℝ) :=
  pointedUnitIidEdgeMarkLaw poissonOneTreeLaw

/-- Raw zero-based finite marks convert back along positive locally finite addresses. -/
theorem map_pred_positiveAddress {α : Type*} (ℓ : PlaneEdgeMarks α) (v : List ℕ) :
    (fun u => ℓ (u.map Nat.pred)) (PlaneTree.positiveAddress v) = ℓ v := by
  simp [PlaneTree.positiveAddress, List.map_map, Function.comp_def]

/-- The fixed-tree rank pushforward used in the conditioned source is measurable. -/
private theorem measurable_pointedShape_uniformEdgeOrderRank (T : Tree) :
    Measurable (fun ℓ : PlaneEdgeMarks ℝ =>
      pointedShape (T, fun u => ℓ (u.map Nat.pred))) := by
  apply measurable_pointedShape.comp
  apply Measurable.prodMk measurable_const
  exact measurable_pi_iff.mpr fun u => measurable_pi_iff.mp measurable_id (u.map Nat.pred)

/-- The conditioned source kernel, with normalized ranks supplied directly by
`uniformEdgeOrderLaw`. It is the zero measure on trees with infinitely many vertices. -/
def scaledUniformEdgeOrderPoissonShapeKernel (T : Tree) :
    Measure (PointedEdgeMarkedTree ℝ) :=
  open scoped Classical in
  if hT : FiniteVertices T then
    Measure.map
      (fun ℓ : PlaneEdgeMarks ℝ => pointedShape (T, fun u => ℓ (u.map Nat.pred)))
      (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
  else 0

/-- The source bind uses probability conditioning `ProbabilityTheory.cond` on size `N = n+1` and
`uniformEdgeOrderLaw` directly. It is supported on finite trees, since every tree in the
conditioning event has exactly `n+1` vertices. -/
def scaledUniformEdgeOrderPoissonShapeMeasure (n : ℕ) :
    Measure (PointedEdgeMarkedTree ℝ) :=
  Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
    scaledUniformEdgeOrderPoissonShapeKernel

/-- The conditioned source kernel is measurable, so its bind is the intended pushforward law. -/
private theorem measurable_scaledUniformEdgeOrderPoissonShapeKernel :
    Measurable scaledUniformEdgeOrderPoissonShapeKernel := by
  apply measurable_of_measurable_on_compl_countable _ countable_finiteVertices
  have hz : ({T : Tree | FiniteVertices T}ᶜ.domRestrict
      scaledUniformEdgeOrderPoissonShapeKernel) = fun _ => 0 := by
    funext T
    have hT : ¬FiniteVertices T.1 := T.property
    simp [scaledUniformEdgeOrderPoissonShapeKernel, hT]
  rw [hz]
  exact measurable_const

/-- Every positive Poisson(1) size class has positive weight, witnessed by a root-star tree. -/
private theorem poissonOne_sizeEvent_ne_zero (n : ℕ) :
    bienaymeLaw (poissonMeasure 1) (sizeEvent (n + 1)) ≠ 0 := by
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]
  refine ⟨PlaneTree.node (List.replicate n PlaneTree.leaf),
    by simp [PlaneTree.size_node, Nat.add_comm], ?_⟩
  rw [PlaneTree.weight_ne_zero_iff]
  intro d hd
  rw [poissonMeasure_singleton]
  positivity

/-- The size-conditioned uniformly edge-ordered Poisson source measure is a probability measure. -/
private theorem isProbabilityMeasure_scaledUniformEdgeOrderPoissonShapeMeasure (n : ℕ) :
    IsProbabilityMeasure (scaledUniformEdgeOrderPoissonShapeMeasure n) := by
  let _ : IsProbabilityMeasure ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)]) :=
    isProbabilityMeasure_cond_sizeEvent _ (poissonOne_sizeEvent_ne_zero n)
  apply MeasureTheory.isProbabilityMeasure_bind
    measurable_scaledUniformEdgeOrderPoissonShapeKernel.aemeasurable
  filter_upwards [ae_cond_mem (μ := bienaymeLaw (poissonMeasure 1))
    (measurableSet_sizeEvent (n + 1))] with T hT
  rw [scaledUniformEdgeOrderPoissonShapeKernel, dite_eq_left hT.1]
  infer_instance

/-- The whole-space source law for Proposition 2.1 of [FerayKortchemski2019]: Poisson(1),
conditioned on `N = n+1` vertices, with normalized uniform edge-order ranks. -/
def scaledUniformEdgeOrderPoissonShapeLaw (n : ℕ) :
    ProbabilityMeasure (PointedEdgeMarkedTree ℝ) :=
  ⟨scaledUniformEdgeOrderPoissonShapeMeasure n,
    by exact isProbabilityMeasure_scaledUniformEdgeOrderPoissonShapeMeasure n⟩

/-- A finite plane tree has size one exactly when it is the leaf. -/
private theorem planeTree_size_eq_one (t : PlaneTree) : t.size = 1 ↔ t = PlaneTree.leaf := by
  cases t using PlaneTree.casesOn with
  | node ts =>
    induction ts with
    | nil => simp [PlaneTree.leaf]
    | cons t ts ih =>
      have ht := t.size_pos
      simp [PlaneTree.size_node, PlaneTree.leaf]
      omega

/-- The Poisson size-one event is the singleton locally finite leaf. -/
private theorem poissonOne_sizeEvent_one :
    sizeEvent 1 = {PlaneTree.leaf.toLocallyFinite} := by
  rw [sizeEvent_eq_image]
  ext T
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (planeTree_size_eq_one t).mp ht ▸ rfl
  · intro hT
    have hT' : T = PlaneTree.leaf.toLocallyFinite := hT
    subst T
    exact ⟨PlaneTree.leaf, (planeTree_size_eq_one PlaneTree.leaf).mpr rfl, rfl⟩

/-- Conditioning the Poisson law on size one gives the dirac mass at the leaf. -/
private theorem poissonOne_cond_size_one :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent 1] =
      Measure.dirac PlaneTree.leaf.toLocallyFinite := by
  rw [poissonOne_sizeEvent_one, ProbabilityTheory.cond, Measure.restrict_singleton,
    smul_smul]
  rw [ENNReal.inv_mul_cancel (by
    rw [← poissonOne_sizeEvent_one]
    exact poissonOne_sizeEvent_ne_zero 0) (measure_ne_top _ _), one_smul]

/-- The rank kernel at the leaf is the pointed singleton dirac mass. -/
private theorem scaledUniformEdgeOrderPoissonShapeKernel_leaf :
    scaledUniformEdgeOrderPoissonShapeKernel PlaneTree.leaf.toLocallyFinite =
      Measure.dirac (pointedShape (LocallyFinite.leaf, fun _ => (0 : ℝ))) := by
  classical
  have hfin := PlaneTree.finiteVertices_toLocallyFinite PlaneTree.leaf
  rw [scaledUniformEdgeOrderPoissonShapeKernel, dite_eq_left hfin]
  have hrep : PlaneTree.equivFiniteVertices.symm
      ⟨PlaneTree.leaf.toLocallyFinite, hfin⟩ = PlaneTree.leaf := by
    apply PlaneTree.toLocallyFinite_injective
    exact congrArg Subtype.val
      (PlaneTree.equivFiniteVertices.apply_symm_apply ⟨PlaneTree.leaf.toLocallyFinite, hfin⟩)
  rw [hrep, uniformEdgeOrderLaw_leaf, Measure.map_dirac'
    (measurable_pointedShape_uniformEdgeOrderRank _)]
  apply congrArg Measure.dirac
  apply congrArg pointedShape
  apply Prod.ext
  · exact PlaneTree.toLocallyFinite_leaf
  · rfl

/-- At singleton size `N = 1`, the source is the point mass at the pointed one-vertex tree with its
empty genuine-edge vector. -/
theorem scaledUniformEdgeOrderPoissonShapeLaw_zero :
    scaledUniformEdgeOrderPoissonShapeLaw 0 =
      ⟨Measure.dirac (pointedShape (LocallyFinite.leaf, fun _ => (0 : ℝ))),
        inferInstance⟩ := by
  apply Subtype.ext
  change scaledUniformEdgeOrderPoissonShapeMeasure 0 = _
  rw [scaledUniformEdgeOrderPoissonShapeMeasure, poissonOne_cond_size_one,
    Measure.dirac_bind measurable_scaledUniformEdgeOrderPoissonShapeKernel,
    scaledUniformEdgeOrderPoissonShapeKernel_leaf]

/-- The radius-one cylinder with exactly one edge and its limiting genuine label in `[0, 1/2]`.
Existence of a normalized representative is invariant under rooted isomorphism; the one-edge
shape has no nontrivial automorphism. -/
def pointedOneEdgeCylinder : Set (PointedEdgeMarkedTree ℝ) :=
  {q | ∃ x : PointedPlaneRep ℝ,
    pointedTruncate 1 q = pointedPlaneMk x ∧
      x.1 = PlaneTree.node [PlaneTree.leaf] ∧ ∀ i, x.2 i ∈ Set.Icc 0 (1 / 2 : ℝ)}

private def pointedOneEdgeFiniteCylinder : Set (PointedEdgeMarkedPlaneTree ℝ) :=
  {q | ∃ x : PointedPlaneRep ℝ, q = pointedPlaneMk x ∧
    x.1 = PlaneTree.node [PlaneTree.leaf] ∧ ∀ i, x.2 i ∈ Set.Icc 0 (1 / 2 : ℝ)}

private def pointedOneEdgePoint (a : ℝ) : PointedEdgeMarkedPlaneTree ℝ :=
  pointedPlaneMk ⟨PlaneTree.node [PlaneTree.leaf], fun _ => a⟩

private theorem continuous_pointedOneEdgePoint : Continuous pointedOneEdgePoint := by
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_pi fun _ => continuous_id))

private theorem pointedOneEdgeFiniteCylinder_eq_image :
    pointedOneEdgeFiniteCylinder = pointedOneEdgePoint '' Set.Icc 0 (1 / 2 : ℝ) := by
  ext q
  constructor
  · rintro ⟨⟨t, m⟩, rfl, ht, hm⟩
    dsimp at ht hm ⊢
    subst t
    refine ⟨m ⟨0, by simp⟩, hm _, ?_⟩
    apply congrArg pointedPlaneMk
    have hm' : (fun _ : Fin ((PlaneTree.node [PlaneTree.leaf]).size - 1) =>
        m ⟨0, by simp⟩) = m := funext fun i => by
      congr 1
      apply Fin.ext
      have hi := i.isLt
      simp_all [PlaneTree.size_node]
    rw [hm']
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨PlaneTree.node [PlaneTree.leaf], fun _ => a⟩, rfl, rfl, fun _ => ha⟩

private theorem isClosed_pointedOneEdgeFiniteCylinder :
    IsClosed pointedOneEdgeFiniteCylinder := by
  rw [pointedOneEdgeFiniteCylinder_eq_image]
  exact (isCompact_Icc.image continuous_pointedOneEdgePoint).isClosed

/-- The one-edge radius-one cylinder is Borel measurable. -/
theorem measurableSet_pointedOneEdgeCylinder : MeasurableSet pointedOneEdgeCylinder := by
  have hset : pointedOneEdgeCylinder = pointedTruncate 1 ⁻¹' pointedOneEdgeFiniteCylinder := by
    ext q
    rfl
  rw [hset]
  exact isClosed_pointedOneEdgeFiniteCylinder.measurableSet.preimage
    (continuous_pointedTruncate 1).measurable

private theorem planeTree_size_eq_two (t : PlaneTree) :
    t.size = 2 ↔ t = PlaneTree.node [PlaneTree.leaf] := by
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
          rw [planeTree_size_eq_one s |>.mp hs]
        | cons r rs =>
          have hs := s.size_pos
          have hr := r.size_pos
          simp [PlaneTree.size_node]
          omega
  · rintro rfl
    simp [PlaneTree.size_node, PlaneTree.leaf]

private theorem truncate_one_of_size_two (t : PlaneTree) (ht : t.size = 2) :
    truncate 1 t.toLocallyFinite = PlaneTree.node [PlaneTree.leaf] := by
  have ht' := (planeTree_size_eq_two t).mp ht
  have hheight : ∀ u, Present t.toLocallyFinite u → u.length ≤ 1 := by
    intro u hu
    obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
    have hv := (PlaneTree.present_toLocallyFinite t v).mp hu
    have hm := (PlaneTree.mem_vertices_iff t v).mpr hv
    rw [ht'] at hm
    simp [PlaneTree.vertices_node, PlaneTree.leaf] at hm
    rcases hm with rfl | rfl <;> simp
  calc
    truncate 1 t.toLocallyFinite = t := by
      apply PlaneTree.toLocallyFinite_injective
      rw [toLocallyFinite_truncate_of_height_bound 1 _ hheight]
    _ = PlaneTree.node [PlaneTree.leaf] := ht'

private theorem pointedShape_uniformMarks_mem_oneEdge (t : PlaneTree) (ht : t.size = 2)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    pointedShape (t.toLocallyFinite, fun u => uniformEdgeOrderMarks t π (u.map Nat.pred)) ∈
      pointedOneEdgeCylinder := by
  have ht' := (planeTree_size_eq_two t).mp ht
  subst t
  refine ⟨⟨truncate 1 (PlaneTree.node [PlaneTree.leaf]).toLocallyFinite,
    planeEdgeMarkVector _ _⟩, rfl, truncate_one_of_size_two _ ht, fun i => ?_⟩
  simp only [planeEdgeMarkVector, markedTruncate_snd]
  have haddr : nonRootDfsAddress
      (truncate 1 (PlaneTree.node [PlaneTree.leaf]).toLocallyFinite) i = [0] := by
    have hm := nonRootDfsAddress_mem _ i
    simp only [truncate_one_of_size_two _ ht] at hm
    simpa [PlaneTree.vertices_node, PlaneTree.leaf] using hm
  rw [haddr]
  have hone : [0] = nonRootDfsAddress (PlaneTree.node [PlaneTree.leaf])
      ⟨0, by simp [PlaneTree.size_node]⟩ := by
    decide
  rw [hone]
  simp [PlaneTree.positiveAddress, List.map_map, Function.comp_def]
  rw [uniformEdgeOrderMarks_nonRootDfsAddress]
  have hzero : (π ⟨0, by simp [PlaneTree.size_node]⟩).val = 0 := by
    have hz := (π ⟨0, by simp [PlaneTree.size_node]⟩).isLt
    simp [PlaneTree.size_node] at hz
    omega
  norm_num [PlaneTree.size_node, hzero]

private theorem ae_oneEdgeCylinder_scaledKernel_sizeTwo {T : Tree} (hT : T ∈ sizeEvent 2) :
    ∀ᵐ q ∂scaledUniformEdgeOrderPoissonShapeKernel T, q ∈ pointedOneEdgeCylinder := by
  classical
  rw [scaledUniformEdgeOrderPoissonShapeKernel, dite_eq_left hT.1]
  refine (MeasureTheory.ae_map_iff
    (measurable_pointedShape_uniformEdgeOrderRank T).aemeasurable
    measurableSet_pointedOneEdgeCylinder).mpr ?_
  let t := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
  have hrep : t.toLocallyFinite = T :=
    congrArg Subtype.val (PlaneTree.equivFiniteVertices.apply_symm_apply ⟨T, hT.1⟩)
  have ht : t.size = 2 := by
    have hn := hT.2
    rw [← hrep, ncard_present_toLocallyFinite] at hn
    exact hn
  change ∀ᵐ ℓ ∂(uniformEdgeOrderLaw t).toMeasure,
    pointedShape (T, fun u => ℓ (u.map Nat.pred)) ∈ pointedOneEdgeCylinder
  rw [← hrep]
  have hmeas : Measurable (fun ℓ : PlaneEdgeMarks ℝ =>
      pointedShape (t.toLocallyFinite, fun u => ℓ (u.map Nat.pred))) := by
    apply measurable_pointedShape.comp
    apply Measurable.prodMk measurable_const
    exact measurable_pi_iff.mpr fun u => measurable_pi_iff.mp measurable_id (u.map Nat.pred)
  let _ : MeasurableSpace (Equiv.Perm (Fin (t.size - 1))) := ⊤
  change ∀ᵐ ℓ ∂Measure.map (uniformEdgeOrderMarks t)
    (uniformOn Set.univ : Measure (Equiv.Perm (Fin (t.size - 1)))), _
  have hp : MeasurableSet ((fun ℓ : PlaneEdgeMarks ℝ =>
      pointedShape (t.toLocallyFinite, fun u => ℓ (u.map Nat.pred))) ⁻¹'
        pointedOneEdgeCylinder) := measurableSet_pointedOneEdgeCylinder.preimage hmeas
  refine (MeasureTheory.ae_map_iff (f := uniformEdgeOrderMarks t)
    (p := fun ℓ => pointedShape (t.toLocallyFinite, fun u => ℓ (u.map Nat.pred)) ∈
      pointedOneEdgeCylinder) (by fun_prop) hp).mpr ?_
  exact Filter.Eventually.of_forall fun π => pointedShape_uniformMarks_mem_oneEdge t ht π

/-- At source size `N = 2` (`n = 1`), the one-edge cylinder has mass one: its unique normalized
rank is exactly `1 / 2`. -/
theorem scaledUniformEdgeOrderPoissonShapeLaw_oneEdgeCylinder_sizeTwo :
    (scaledUniformEdgeOrderPoissonShapeLaw 1).toMeasure pointedOneEdgeCylinder = 1 := by
  calc
    (scaledUniformEdgeOrderPoissonShapeLaw 1).toMeasure pointedOneEdgeCylinder =
        (scaledUniformEdgeOrderPoissonShapeLaw 1).toMeasure Set.univ := by
      apply measure_of_measure_compl_eq_zero
      change Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent 2])
        scaledUniformEdgeOrderPoissonShapeKernel pointedOneEdgeCylinderᶜ = 0
      rw [Measure.bind_apply measurableSet_pointedOneEdgeCylinder.compl
        measurable_scaledUniformEdgeOrderPoissonShapeKernel.aemeasurable]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_cond_mem (μ := bienaymeLaw (poissonMeasure 1))
        (measurableSet_sizeEvent 2)] with T hT
      exact ae_iff.mp (ae_oneEdgeCylinder_scaledKernel_sizeTwo hT)
    _ = 1 := measure_univ

private theorem ae_genuineLabelsDistinct_scaledKernel (T : Tree) :
    ∀ᵐ q ∂scaledUniformEdgeOrderPoissonShapeKernel T, pointedGenuineLabelsDistinct q := by
  classical
  by_cases hT : FiniteVertices T
  · rw [scaledUniformEdgeOrderPoissonShapeKernel, dite_eq_left hT]
    rw [MeasureTheory.ae_map_iff (measurable_pointedShape_uniformEdgeOrderRank T).aemeasurable
      measurableSet_pointedGenuineLabelsDistinct]
    let t := PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩
    have hrep : t.toLocallyFinite = T := by
      exact congrArg Subtype.val (PlaneTree.equivFiniteVertices.apply_symm_apply ⟨T, hT⟩)
    change ∀ᵐ ℓ ∂(uniformEdgeOrderLaw t).toMeasure,
      GenuineLabelsDistinct (T, fun u => ℓ (u.map Nat.pred))
    rw [← hrep]
    let _ : MeasurableSpace (Equiv.Perm (Fin (t.size - 1))) := ⊤
    change ∀ᵐ ℓ ∂Measure.map (uniformEdgeOrderMarks t)
      (uniformOn Set.univ : Measure (Equiv.Perm (Fin (t.size - 1)))), _
    have hall : ∀ π, GenuineLabelsDistinct (t.toLocallyFinite,
        fun u => uniformEdgeOrderMarks t π (u.map Nat.pred)) :=
      genuineLabelsDistinct_uniformEdgeOrderMarks t
    rw [MeasureTheory.ae_map_iff (by fun_prop)
      (measurableSet_genuineLabelsDistinct_mapPred t.toLocallyFinite)]
    exact Filter.Eventually.of_forall hall
  · simp [scaledUniformEdgeOrderPoissonShapeKernel, hT]

/-- The source has pairwise distinct genuine labels almost surely, since a uniform permutation
assigns distinct ranks to distinct genuine DFS edges. This also holds vacuously at size one. -/
theorem ae_genuineLabelsDistinct_scaledUniformEdgeOrderPoissonShapeLaw (n : ℕ) :
    ∀ᵐ q ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure,
      pointedGenuineLabelsDistinct q := by
  rw [ae_iff]
  change Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
    scaledUniformEdgeOrderPoissonShapeKernel {q | pointedGenuineLabelsDistinct q}ᶜ = 0
  rw [Measure.bind_apply measurableSet_pointedGenuineLabelsDistinct.compl
    measurable_scaledUniformEdgeOrderPoissonShapeKernel.aemeasurable]
  have hz : (fun T => scaledUniformEdgeOrderPoissonShapeKernel T
      {q | pointedGenuineLabelsDistinct q}ᶜ) = fun _ => 0 := by
    funext T
    exact ae_iff.mp (ae_genuineLabelsDistinct_scaledKernel T)
  rw [hz]
  simp

/-- **Proposition 2.1 of [FerayKortchemski2019].** Normalized uniformly edge-ordered Poisson(1)
trees of size `n+1` converge weakly on the whole pointed locally finite shape space to the pointed
iid unit-marked Poisson(1) Kesten tree. The proof upgrades fixed-cylinder limits using the
finite-ball basis and null-frontier uniforms, not just finite-dimensional marginals. -/
theorem tendsto_shape_uniformEdgeOrder_poisson_one :
    Tendsto scaledUniformEdgeOrderPoissonShapeLaw atTop
      (𝓝 poissonOnePointedUnitIidEdgeMarkLaw) :=
  tendsto_pointed_uniformEdgeOrder_poisson_one_of_eq _ _ (fun _ => rfl) rfl

private def pointedVertexEquivMem (t : PlaneTree) : t.Vertex ≃ {u // u ∈ t.vertices} where
  toFun u := ⟨u.1, (PlaneTree.mem_vertices_iff t u.1).mpr u.2⟩
  invFun u := ⟨u.1, (PlaneTree.mem_vertices_iff t u.1).mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] private def pointedVertexFintype (t : PlaneTree) : Fintype t.Vertex :=
  Fintype.ofEquiv _ (pointedVertexEquivMem t).symm

private theorem planeTree_size_eq_of_vertexEquiv {t s : PlaneTree} (f : t.Vertex ≃ s.Vertex) :
    t.size = s.size := by
  have hcard (a : PlaneTree) : @Fintype.card a.Vertex (pointedVertexFintype a) = a.size := by
    rw [@Fintype.card_congr _ _ (pointedVertexFintype a) _ (pointedVertexEquivMem a)]
    let e : {u // u ∈ a.vertices} ≃ ↥a.vertices.toFinset :=
      Equiv.subtypeEquivRight (by simp)
    calc
      Fintype.card {u // u ∈ a.vertices} = Fintype.card ↥a.vertices.toFinset :=
        Fintype.card_congr e
      _ = a.vertices.toFinset.card := Fintype.card_coe _
      _ = a.vertices.length := List.toFinset_card_of_nodup a.nodup_vertices
      _ = a.size := PlaneTree.length_vertices a
  calc
    t.size = @Fintype.card t.Vertex (pointedVertexFintype t) := (hcard t).symm
    _ = @Fintype.card s.Vertex (pointedVertexFintype s) :=
      @Fintype.card_congr _ _ (pointedVertexFintype t) (pointedVertexFintype s) f
    _ = s.size := hcard s

private theorem pointedOneEdge_mem_iff (x : EdgeMarkedTree unitInterval) :
    pointedShape (x.1, fun u => (x.2 u : ℝ)) ∈ pointedOneEdgeCylinder ↔
      LocallyFinite.degree x.1 = 1 ∧ (x.2 [1] : ℝ) ∈ Set.Icc 0 (1 / 2 : ℝ) := by
  constructor
  · rintro ⟨z, hz, htree, hlabels⟩
    change pointedPlaneMk ⟨truncate 1 x.1,
      edgeMarkVector (truncate 1 x.1) (fun u => (x.2 u : ℝ))⟩ = pointedPlaneMk z at hz
    obtain ⟨f, hf, hmarks⟩ := (pointedPlaneMk_eq_iff _ _).mp hz
    have hsize : (truncate 1 x.1).size = z.1.size := planeTree_size_eq_of_vertexEquiv f
    have htwo : (truncate 1 x.1).size = 2 := by
      rw [hsize, htree]
      simp [PlaneTree.size_node, PlaneTree.leaf]
    have htr : truncate 1 x.1 = PlaneTree.node [PlaneTree.leaf] :=
      (planeTree_size_eq_two _).mp htwo
    have hdeg : LocallyFinite.degree x.1 = 1 := by
      have hd := congrArg PlaneTree.rootDegree htr
      simpa [truncate, PlaneTree.rootDegree] using hd
    refine ⟨hdeg, ?_⟩
    let i : Fin ((truncate 1 x.1).size - 1) := ⟨0, by simp [htwo]⟩
    obtain ⟨j, hjaddr, hj⟩ := hmarks i
    have haddr : nonRootDfsAddress (truncate 1 x.1) i = [0] := by
      have hm := nonRootDfsAddress_mem _ i
      simp only [htr] at hm
      simpa [PlaneTree.vertices_node, PlaneTree.leaf] using hm
    have hraw : (x.2 [1] : ℝ) = z.2 j := by
      simpa [edgeMarkVector, haddr, PlaneTree.positiveAddress] using hj
    rw [hraw]
    exact hlabels j
  · rintro ⟨hdeg, hlabel⟩
    have htr : truncate 1 x.1 = PlaneTree.node [PlaneTree.leaf] := by
      simp [truncate, hdeg, PlaneTree.leaf]
    refine ⟨⟨truncate 1 x.1,
      edgeMarkVector (truncate 1 x.1) (fun u => (x.2 u : ℝ))⟩, rfl, htr, fun i => ?_⟩
    have haddr : nonRootDfsAddress (truncate 1 x.1) i = [0] := by
      have hm := nonRootDfsAddress_mem _ i
      simp only [htr] at hm
      simpa [PlaneTree.vertices_node, PlaneTree.leaf] using hm
    change (x.2 (PlaneTree.positiveAddress (nonRootDfsAddress (truncate 1 x.1) i)) : ℝ) ∈ _
    rw [haddr]
    exact hlabel

private theorem poissonOne_degree_one :
    poissonOneTreeLaw.toMeasure {T | LocallyFinite.degree T = 1} =
      ENNReal.ofReal (Real.exp (-1)) := by
  rw [show {T | LocallyFinite.degree T = 1} = LocallyFinite.degree ⁻¹' {1} by rfl,
    ← Measure.map_apply continuous_degree.measurable (measurableSet_singleton 1)]
  change (treeLaw (poissonMeasure 1) _ _).map LocallyFinite.degree {1} = _
  rw [treeLaw_map_degree]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
  simp [sizeBiased_apply, poissonMeasure_singleton, offspringMean_poisson_one]

private theorem unitIid_one_interval :
    unitIidEdgeMarkLaw.toMeasure {ℓ | (ℓ [1] : ℝ) ∈ Set.Icc 0 (1 / 2 : ℝ)} = 1 / 2 := by
  let S : Set unitInterval := {z | (z : ℝ) ∈ Set.Icc 0 (1 / 2 : ℝ)}
  have hSmeas : MeasurableSet S := measurableSet_Icc.preimage measurable_subtype_coe
  have himage : Subtype.val '' S = Set.Icc 0 (1 / 2 : ℝ) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, ⟨hy.1, by linarith [hy.2]⟩⟩, hy, rfl⟩
  change (Measure.infinitePi (fun _ : Address => (volume : Measure unitInterval)))
    ((fun ℓ => ℓ [1]) ⁻¹' S) = _
  rw [← Measure.map_apply (measurable_pi_apply [1]) hSmeas]
  rw [Measure.infinitePi_map_eval, unitInterval.volume_apply, himage, Real.volume_Icc]
  rw [sub_zero, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Under the Poisson(1) Kesten target, the one-edge radius-one cylinder has mass `e⁻¹ / 2`:
root degree one has size-biased Poisson mass `e⁻¹`, and the uniform label interval has mass
`1/2`. -/
theorem poissonOnePointedUnitIidEdgeMarkLaw_oneEdgeCylinder :
    (poissonOnePointedUnitIidEdgeMarkLaw.toMeasure pointedOneEdgeCylinder).toReal =
      Real.exp (-1) / 2 := by
  change (Measure.map (fun x : EdgeMarkedTree unitInterval =>
    pointedShape (x.1, fun u => (x.2 u : ℝ)))
    (poissonOneTreeLaw.prod unitIidEdgeMarkLaw).toMeasure pointedOneEdgeCylinder).toReal = _
  rw [Measure.map_apply measurable_pointedShape_unitIntervalCoe
    measurableSet_pointedOneEdgeCylinder]
  have hpre : (fun x : EdgeMarkedTree unitInterval =>
      pointedShape (x.1, fun u => (x.2 u : ℝ))) ⁻¹' pointedOneEdgeCylinder =
      {T | LocallyFinite.degree T = 1} ×ˢ
        {ℓ | (ℓ [1] : ℝ) ∈ Set.Icc 0 (1 / 2 : ℝ)} := by
    ext x
    exact pointedOneEdge_mem_iff x
  rw [hpre]
  change ((poissonOneTreeLaw.toMeasure.prod unitIidEdgeMarkLaw.toMeasure)
    ({T | LocallyFinite.degree T = 1} ×ˢ
      {ℓ | (ℓ [1] : ℝ) ∈ Set.Icc 0 (1 / 2 : ℝ)})).toReal = _
  rw [Measure.prod_prod, poissonOne_degree_one, unitIid_one_interval]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  norm_num
  ring


private def pointedOneEdgePlaneTree : PlaneTree := PlaneTree.node [PlaneTree.leaf]

private def pointedOneEdgeRawFiniteSet : Set (PointedPlaneRep ℝ) :=
  {x | x.1 = pointedOneEdgePlaneTree ∧ ∀ i, x.2 i ∈ Set.Icc 0 (1 / 2 : ℝ)}

private def pointedOneEdgeVectorSet : Set (Fin (pointedOneEdgePlaneTree.size - 1) → ℝ) :=
  {v | ∀ i, v i ∈ Set.Icc 0 (1 / 2 : ℝ)}

private def pointedOneEdgeVectorIndex : Fin (pointedOneEdgePlaneTree.size - 1) :=
  ⟨0, by simp [pointedOneEdgePlaneTree, PlaneTree.size_node, PlaneTree.leaf]⟩

private def pointedOneEdgeTargetRep (x : EdgeMarkedTree unitInterval) : PointedPlaneRep ℝ :=
  ⟨truncate 1 x.1, edgeMarkVector (truncate 1 x.1) (fun u => (x.2 u : ℝ))⟩

private theorem pointedPlaneMk_mem_pointedOneEdgeFiniteCylinder_iff (x : PointedPlaneRep ℝ) :
    pointedPlaneMk x ∈ pointedOneEdgeFiniteCylinder ↔ x ∈ pointedOneEdgeRawFiniteSet := by
  constructor
  · rintro ⟨z, hz, htree, hlabels⟩
    obtain ⟨f, hf, hmarks⟩ := (pointedPlaneMk_eq_iff _ _).mp hz
    have hsize : x.1.size = z.1.size := planeTree_size_eq_of_vertexEquiv f
    have htwo : x.1.size = 2 := by
      rw [hsize, htree]
      simp [PlaneTree.size_node, PlaneTree.leaf]
    have ht : x.1 = pointedOneEdgePlaneTree := (planeTree_size_eq_two _).mp htwo
    refine ⟨ht, fun i => ?_⟩
    obtain ⟨j, hjaddr, hj⟩ := hmarks i
    rw [hj]
    exact hlabels j
  · intro hx
    exact ⟨x, rfl, hx.1, hx.2⟩

private theorem continuous_pointedOneEdgeTargetRep : Continuous pointedOneEdgeTargetRep := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_sigma_iff] at hU
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let t := truncate 1 x.1
  refine ⟨{y | truncate 1 y.1 = t} ∩
    (fun y : EdgeMarkedTree unitInterval =>
      edgeMarkVector t (fun u => (y.2 u : ℝ))) ⁻¹'
      ((fun z : Fin (t.size - 1) → ℝ => (⟨t, z⟩ : PointedPlaneRep ℝ)) ⁻¹' U),
    ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyU⟩
    change pointedOneEdgeTargetRep y ∈ U
    rw [pointedOneEdgeTargetRep, hy]
    exact hyU
  · have htU : IsOpen ((fun z : Fin (t.size - 1) → ℝ =>
        (⟨t, z⟩ : PointedPlaneRep ℝ)) ⁻¹' U) := hU t
    exact ((pointed_isOpen_truncate_eq 1 t).preimage continuous_fst).inter
      (((continuous_edgeMarkVector t).comp
        (continuous_pi fun u => continuous_subtype_val.comp ((continuous_apply u).comp
          continuous_snd))).isOpen_preimage _ htU)
  · exact ⟨rfl, hx⟩

private theorem frontier_pointedOneEdgeRawFiniteSet_subset :
    frontier pointedOneEdgeRawFiniteSet ⊆
      Sigma.mk pointedOneEdgePlaneTree ''
        ((fun v => v pointedOneEdgeVectorIndex) ⁻¹' frontier (Set.Icc 0 (1 / 2 : ℝ))) := by
  let R := pointedOneEdgeRawFiniteSet
  let V := pointedOneEdgeVectorSet
  let i := pointedOneEdgeVectorIndex
  have hRimage : R = Sigma.mk pointedOneEdgePlaneTree '' V := by
    ext x
    rcases x with ⟨t, v⟩
    by_cases ht : t = pointedOneEdgePlaneTree
    · subst t
      constructor
      · intro hx
        exact ⟨v, hx.2, rfl⟩
      · rintro ⟨w, hw, heq⟩
        cases heq
        exact ⟨rfl, hw⟩
    · simp [R, pointedOneEdgeRawFiniteSet, ht, eq_comm]
  have hpreV : Sigma.mk pointedOneEdgePlaneTree ⁻¹' R = V := by
    rw [hRimage]
    exact Set.preimage_image_eq _ sigma_mk_injective
  have hprefront : Sigma.mk pointedOneEdgePlaneTree ⁻¹' frontier R = frontier V := by
    rw [isOpenMap_sigmaMk.preimage_frontier_eq_frontier_preimage continuous_sigmaMk]
    exact congrArg frontier hpreV
  have hV : V = (fun v : Fin (pointedOneEdgePlaneTree.size - 1) → ℝ => v i) ⁻¹'
      Set.Icc 0 (1 / 2 : ℝ) := by
    ext v
    change (∀ j, v j ∈ Set.Icc 0 (1 / 2 : ℝ)) ↔ _
    refine ⟨fun hv => hv i, fun hv j => ?_⟩
    have hji : j = i := by
      apply Fin.ext
      have hj := j.isLt
      simp [i, pointedOneEdgeVectorIndex, pointedOneEdgePlaneTree,
        PlaneTree.size_node, PlaneTree.leaf] at hj ⊢
      omega
    simpa [hji] using hv
  have hopenV : (fun v : Fin (pointedOneEdgePlaneTree.size - 1) → ℝ => v i) ⁻¹'
      frontier (Set.Icc 0 (1 / 2 : ℝ)) =
      frontier ((fun v : Fin (pointedOneEdgePlaneTree.size - 1) → ℝ => v i) ⁻¹'
        Set.Icc 0 (1 / 2 : ℝ)) :=
    (isOpenMap_eval i).preimage_frontier_eq_frontier_preimage (continuous_apply i) _
  intro x hx
  have hrange : x ∈ Set.range (Sigma.mk pointedOneEdgePlaneTree) := by
    apply closure_minimal ?_ isClosed_range_sigmaMk hx.1
    change R ⊆ Set.range (Sigma.mk pointedOneEdgePlaneTree)
    rw [hRimage]
    exact Set.image_subset_range _ _
  obtain ⟨v, rfl⟩ := hrange
  refine ⟨v, ?_, rfl⟩
  have hv : v ∈ frontier V := by
    rw [← hprefront]
    exact hx
  change v ∈ (fun v : Fin (pointedOneEdgePlaneTree.size - 1) → ℝ => v i) ⁻¹'
    frontier (Set.Icc 0 (1 / 2 : ℝ))
  rw [hopenV, ← hV]
  exact hv

private theorem unitIidEdgeMarkLaw_real_eq_zero (a : ℝ) :
    unitIidEdgeMarkLaw.toMeasure {ℓ | (ℓ [1] : ℝ) = a} = 0 := by
  let A : Set unitInterval := {z | (z : ℝ) = a}
  have hA : MeasurableSet A := (measurableSet_singleton a).preimage measurable_subtype_coe
  have hu := unitMarkLaw_measure_singleton a
  rw [unitMarkLaw_apply (measurableSet_singleton a)] at hu
  change (Measure.infinitePi (fun _ : Address => (volume : Measure unitInterval)))
    ((fun ℓ => ℓ [1]) ⁻¹' A) = 0
  rw [← Measure.map_apply (measurable_pi_apply [1]) hA, Measure.infinitePi_map_eval]
  exact hu

private theorem unitIidEdgeMarkLaw_oneIntervalFrontier :
    unitIidEdgeMarkLaw.toMeasure
      {ℓ | (ℓ [1] : ℝ) ∈ frontier (Set.Icc 0 (1 / 2 : ℝ))} = 0 := by
  rw [frontier_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply measure_mono_null (t := {ℓ | (ℓ [1] : ℝ) = 0} ∪ {ℓ | (ℓ [1] : ℝ) = 1 / 2})
  · intro ℓ hℓ
    exact hℓ
  · exact measure_union_null (unitIidEdgeMarkLaw_real_eq_zero 0)
      (unitIidEdgeMarkLaw_real_eq_zero (1 / 2))

private theorem frontier_pointedOneEdgeCylinder_null :
    poissonOnePointedUnitIidEdgeMarkLaw.toMeasure (frontier pointedOneEdgeCylinder) = 0 := by
  let μ : Measure (EdgeMarkedTree unitInterval) :=
    (poissonOneTreeLaw.prod unitIidEdgeMarkLaw).toMeasure
  have hcyl : pointedOneEdgeCylinder = pointedTruncate 1 ⁻¹' pointedOneEdgeFiniteCylinder := rfl
  have hsat : pointedPlaneMk ⁻¹' pointedOneEdgeFiniteCylinder = pointedOneEdgeRawFiniteSet := by
    ext x
    exact pointedPlaneMk_mem_pointedOneEdgeFiniteCylinder_iff x
  have hlaw : Measure.map (pointedTruncate 1)
      poissonOnePointedUnitIidEdgeMarkLaw.toMeasure =
        Measure.map (pointedPlaneMk ∘ pointedOneEdgeTargetRep) μ := by
    let G : EdgeMarkedTree unitInterval → EdgeMarkedTree ℝ := fun x =>
      (x.1, fun u => (x.2 u : ℝ))
    have hG : Measurable G := by
      apply Measurable.prodMk measurable_fst
      exact measurable_pi_iff.mpr fun u =>
        measurable_subtype_coe.comp ((measurable_pi_iff.mp measurable_id u).comp measurable_snd)
    have htarget : Measure.map
        (fun x : EdgeMarkedTree unitInterval => pointedShape (x.1, fun u => (x.2 u : ℝ))) μ =
        Measure.map pointedShape (Measure.map G μ) := by
      rw [Measure.map_map measurable_pointedShape hG]
      rfl
    change Measure.map (pointedTruncate 1) (Measure.map
      (fun x : EdgeMarkedTree unitInterval => pointedShape (x.1, fun u => (x.2 u : ℝ))) μ) =
        Measure.map (pointedPlaneMk ∘ pointedOneEdgeTargetRep) μ
    rw [htarget, Measure.map_map (continuous_pointedTruncate 1).measurable measurable_pointedShape]
    rw [Measure.map_map
      ((continuous_pointedTruncate 1).comp continuous_pointedShape).measurable hG]
    congr 1
  rw [hcyl]
  apply measure_mono_null ((continuous_pointedTruncate 1).frontier_preimage_subset
    pointedOneEdgeFiniteCylinder)
  rw [← Measure.map_apply (continuous_pointedTruncate 1).measurable measurableSet_frontier, hlaw]
  have hmaprep : Measurable (pointedPlaneMk ∘ pointedOneEdgeTargetRep) := by
    apply Continuous.measurable
    exact continuous_quot_mk.comp continuous_pointedOneEdgeTargetRep
  rw [Measure.map_apply hmaprep measurableSet_frontier]
  change μ (pointedOneEdgeTargetRep ⁻¹' (pointedPlaneMk ⁻¹'
    frontier pointedOneEdgeFiniteCylinder)) = 0
  rw [pointedPlaneMk_isOpenMap.preimage_frontier_eq_frontier_preimage continuous_quot_mk, hsat]
  apply measure_mono_null (μ := μ)
    (s := pointedOneEdgeTargetRep ⁻¹' frontier pointedOneEdgeRawFiniteSet)
    (t := {T : Tree | LocallyFinite.degree T = 1} ×ˢ
      {ℓ : Address → unitInterval | (ℓ [1] : ℝ) ∈ frontier (Set.Icc 0 (1 / 2 : ℝ))})
  · intro x hx
    obtain ⟨v, hv, heq⟩ := frontier_pointedOneEdgeRawFiniteSet_subset hx
    have htr : truncate 1 x.1 = pointedOneEdgePlaneTree := congrArg Sigma.fst heq.symm
    have hdeg : LocallyFinite.degree x.1 = 1 := by
      have hd := congrArg PlaneTree.rootDegree htr
      simpa [truncate, pointedOneEdgePlaneTree, PlaneTree.rootDegree] using hd
    refine ⟨hdeg, ?_⟩
    rw [pointedOneEdgeTargetRep, htr] at heq
    cases heq
    have haddr : nonRootDfsAddress pointedOneEdgePlaneTree pointedOneEdgeVectorIndex = [0] := by
      decide
    change (x.2 (PlaneTree.positiveAddress
      (nonRootDfsAddress pointedOneEdgePlaneTree pointedOneEdgeVectorIndex)) : ℝ) ∈
        frontier (Set.Icc 0 (1 / 2 : ℝ)) at hv
    simpa [haddr, PlaneTree.positiveAddress] using hv
  · change μ ({T : Tree | LocallyFinite.degree T = 1} ×ˢ
      {ℓ | (ℓ [1] : ℝ) ∈ frontier (Set.Icc 0 (1 / 2 : ℝ))}) = 0
    change (poissonOneTreeLaw.prod unitIidEdgeMarkLaw).toMeasure
      ({T : Tree | LocallyFinite.degree T = 1} ×ˢ
        {ℓ | (ℓ [1] : ℝ) ∈ frontier (Set.Icc 0 (1 / 2 : ℝ))}) = 0
    change (poissonOneTreeLaw.toMeasure.prod unitIidEdgeMarkLaw.toMeasure)
      ({T : Tree | LocallyFinite.degree T = 1} ×ˢ
        {ℓ | (ℓ [1] : ℝ) ∈ frontier (Set.Icc 0 (1 / 2 : ℝ))}) = 0
    rw [Measure.prod_prod, unitIidEdgeMarkLaw_oneIntervalFrontier, mul_zero]

/-- The whole-space weak limit and the null frontier of the one-edge cylinder give convergence
of its source masses by Portmanteau. The limiting mass is `e⁻¹ / 2`. -/
theorem tendsto_poisson_one_oneEdgeCylinder :
    Tendsto (fun n => (scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure
      pointedOneEdgeCylinder) atTop
        (𝓝 (poissonOnePointedUnitIidEdgeMarkLaw.toMeasure
        pointedOneEdgeCylinder)) := by
  apply tendsto_measure_of_null_frontier (fun G hG =>
    le_liminf_open_pointed_uniformEdgeOrder_poisson_one_of_eq _ _ (fun _ => rfl) rfl G hG)
  exact frontier_pointedOneEdgeCylinder_null

end BGW.Spine

end
