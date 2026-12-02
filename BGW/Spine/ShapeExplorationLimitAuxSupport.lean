/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.ShapeExploration
import all BGW.Spine.ShapeLocalLimit
import all BGW.Spine.OneEnded

/-!
# Finite-ball support of explored shapes

The number of vertices in a finite pointed ball is continuous and descends to the non-plane
quotient. Eventual stabilization of this number at `n+1` is a measurable event contained in
the finite-vertex and total-size-`n+1` events.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped Topology unitInterval

namespace BGW.Spine

private def pointedPlaneSize {α : Type*} : PointedEdgeMarkedPlaneTree α → ℕ :=
  Quotient.lift (fun x => x.1.size) (by
    rintro x y ⟨f, _, _⟩
    exact planeTree_size_eq_of_vertexEquiv f)

private theorem continuous_pointedPlaneSize {α : Type*} [TopologicalSpace α] :
    Continuous (pointedPlaneSize : PointedEdgeMarkedPlaneTree α → ℕ) := by
  apply continuous_quot_lift
  apply continuous_sigma_iff.mpr
  intro t
  change Continuous (fun _ : Fin (t.size - 1) → α => t.size)
  exact continuous_const

private def pointedBallSize {α : Type*} (k : ℕ) :
    PointedEdgeMarkedTree α → ℕ :=
  pointedPlaneSize ∘ pointedTruncate k

@[simp] private theorem pointedBallSize_shape {α : Type*}
    (k : ℕ) (x : EdgeMarkedTree α) :
    pointedBallSize k (pointedShape x) = (truncate k x.1).size := rfl

private theorem continuous_pointedBallSize {α : Type*} [TopologicalSpace α] (k : ℕ) :
    Continuous (pointedBallSize (α := α) k) :=
  continuous_pointedPlaneSize.comp (continuous_pointedTruncate k)

private def StableBallSize (n : ℕ) (q : PointedEdgeMarkedTree ℝ) : Prop :=
  ∃ b, ∀ k ≥ b, pointedBallSize k q = n + 1

private theorem measurableSet_stableBallSize (n : ℕ) :
    MeasurableSet {q : PointedEdgeMarkedTree ℝ | StableBallSize n q} := by
  rw [show {q : PointedEdgeMarkedTree ℝ | StableBallSize n q} =
    ⋃ b : ℕ, ⋂ k : ℕ, ⋂ (_ : b ≤ k),
      pointedBallSize k ⁻¹' {n + 1} by
    ext q
    simp only [StableBallSize, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]]
  apply MeasurableSet.iUnion
  intro b
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro _
  exact (continuous_pointedBallSize k).measurable (measurableSet_singleton _)

private theorem stableBallSize_of_mem_sizeEvent {T : Tree} {n : ℕ}
    (hT : T ∈ sizeEvent (n + 1)) (x : EdgeMarkedTree ℝ) (hx : x.1 = T) :
    StableBallSize n (pointedShape x) := by
  subst T
  obtain ⟨b, hb⟩ := hT.1.exists_height_bound
  refine ⟨b, fun k hk => ?_⟩
  have htr : (truncate k x.1).toLocallyFinite = x.1 :=
    toLocallyFinite_truncate_of_height_bound k x.1 fun u hu => (hb u hu).trans hk
  calc
    (truncate k x.1).size = {u : Address |
        Present (truncate k x.1).toLocallyFinite u}.ncard :=
      (ncard_present_toLocallyFinite _).symm
    _ = {u : Address | Present x.1 u}.ncard := by rw [htr]
    _ = n + 1 := hT.2

private theorem ballSize_lower_bound_of_infinite {T : Tree} (hT : ¬FiniteVertices T)
    (k : ℕ) : k + 1 ≤ (truncate k T).size := by
  obtain ⟨r, hr⟩ := (exists_infiniteRay_iff_not_finiteVertices T).mpr hT
  let s : Set Address := (fun i => rayAddress r i) '' Set.Iic k
  have hs : s ⊆ {u : Address | Present (truncate k T).toLocallyFinite u} := by
    rintro u ⟨i, hi, rfl⟩
    obtain ⟨v, hv⟩ := PlaneTree.exists_positiveAddress_of_present (hr i)
    have hp : Present T (PlaneTree.positiveAddress v) := by
      rw [hv]
      exact hr i
    have hl : (PlaneTree.positiveAddress v).length ≤ k := by
      rw [hv, rayAddress_length]
      exact hi
    change Present (truncate k T).toLocallyFinite (rayAddress r i)
    rw [← hv, PlaneTree.present_toLocallyFinite]
    exact (pointed_isVertex_truncate_iff T k v).mpr
      ⟨hp, by simpa [PlaneTree.positiveAddress] using hl⟩
  have hc := Set.ncard_le_ncard hs (PlaneTree.finiteVertices_toLocallyFinite (truncate k T))
  have hinj : Function.Injective (rayAddress r) := by
    intro m n h
    have hl := congrArg List.length h
    simpa only [rayAddress_length] using hl
  rw [Set.ncard_image_of_injective _ hinj,
    show Set.Iic k = ↑(Finset.range (k + 1)) by
      ext j
      simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_range]
      omega,
    Set.ncard_coe_finset, Finset.card_range] at hc
  exact hc.trans_eq (ncard_present_toLocallyFinite _)

private theorem finite_of_stableBallSize {n : ℕ} {T : Tree}
    (h : StableBallSize n (pointedShape (T, fun _ => (0 : ℝ)))) : FiniteVertices T := by
  by_contra hfin
  obtain ⟨b, hb⟩ := h
  let k := max b (n + 2)
  have hk := hb k (le_max_left _ _)
  have hl := ballSize_lower_bound_of_infinite hfin k
  change k + 1 ≤ pointedBallSize k (pointedShape (T, fun _ => (0 : ℝ))) at hl
  rw [hk] at hl
  have hkn : n + 2 ≤ k := le_max_right _ _
  omega

private theorem stableBallSize_imp {n : ℕ} {q : PointedEdgeMarkedTree ℝ}
    (h : StableBallSize n q) : PointedFiniteVertices q ∧ pointedSize q = n + 1 := by
  refine Quotient.inductionOn q ?_ h
  intro x h
  have hz : StableBallSize n (pointedShape (x.1, fun _ => (0 : ℝ))) := by
    obtain ⟨b, hb⟩ := h
    refine ⟨b, fun k hk => ?_⟩
    have hbk := hb k hk
    change (truncate k x.1).size = n + 1 at hbk
    exact hbk
  have hfin : FiniteVertices x.1 := finite_of_stableBallSize hz
  change PointedFiniteVertices (pointedShape x) ∧ pointedSize (pointedShape x) = n + 1
  constructor
  · exact (pointedFiniteVertices_shape x).mpr hfin
  obtain ⟨b, hb⟩ := hfin.exists_height_bound
  obtain ⟨c, hc⟩ := hz
  let k := max b c
  have hk' : pointedBallSize k (pointedShape (x.1, fun _ => (0 : ℝ))) = n + 1 :=
    hc k (le_max_right _ _)
  change (truncate k x.1).size = n + 1 at hk'
  have htr : (truncate k x.1).toLocallyFinite = x.1 :=
    toLocallyFinite_truncate_of_height_bound k x.1 fun u hu => (hb u hu).trans (le_max_left _ _)
  rw [pointedSize_shape]
  calc
    vertexCount x.1 = {u : Address | Present x.1 u}.ncard := rfl
    _ = {u : Address | Present (truncate k x.1).toLocallyFinite u}.ncard := by rw [htr]
    _ = (truncate k x.1).size := ncard_present_toLocallyFinite _
    _ = n + 1 := hk'

private theorem stableBallSize_iff {n : ℕ} {q : PointedEdgeMarkedTree ℝ} :
    StableBallSize n q ↔ PointedFiniteVertices q ∧ pointedSize q = n + 1 := by
  refine ⟨stableBallSize_imp, ?_⟩
  refine Quotient.inductionOn q ?_
  intro x h
  apply stableBallSize_of_mem_sizeEvent (T := x.1) (n := n) ?_ x rfl
  refine ⟨(pointedFiniteVertices_shape x).mp h.1, ?_⟩
  change pointedSize (pointedShape x) = n + 1
  exact h.2

private theorem ae_stableBallSize_scaledUniformEdgeOrderPoissonShapeLaw (n : ℕ) :
    ∀ᵐ q ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure, StableBallSize n q := by
  rw [ae_iff]
  change Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
    scaledUniformEdgeOrderPoissonShapeKernel {q | StableBallSize n q}ᶜ = 0
  rw [Measure.bind_apply (measurableSet_stableBallSize n).compl
    measurable_scaledUniformEdgeOrderPoissonShapeKernel.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_cond_mem (μ := bienaymeLaw (poissonMeasure 1))
    (measurableSet_sizeEvent (n + 1))] with T hT
  rw [scaledUniformEdgeOrderPoissonShapeKernel, dite_eq_left hT.1]
  let t := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
  rw [Measure.map_apply (measurable_pointedShape_uniformEdgeOrderRank T)
    (measurableSet_stableBallSize n).compl]
  have hpre : (fun ℓ : PlaneEdgeMarks ℝ =>
      pointedShape (T, fun u => ℓ (u.map Nat.pred))) ⁻¹'
      {q | StableBallSize n q}ᶜ = ∅ := by
    ext ℓ
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hbad
    exact hbad (stableBallSize_of_mem_sizeEvent hT
      (T, fun u => ℓ (u.map Nat.pred)) rfl)
  rw [hpre]
  simp


end BGW.Spine

end
