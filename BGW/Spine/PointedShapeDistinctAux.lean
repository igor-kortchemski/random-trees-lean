/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.PointedShape

/-!
# Borel measurability of genuine-label distinctness

Finite label distinctness is open on finite pointed balls. Global distinctness is the countable
intersection of these finite-ball events.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval BoundedContinuousFunction

namespace BGW.Spine

private def finiteLabelsDistinct {α : Type*} : PointedEdgeMarkedPlaneTree α → Prop :=
  fun q => ∀ x, pointedPlaneMk x = q → Function.Injective x.2

private theorem finiteLabelsDistinct_mk {α : Type*} (x : PointedPlaneRep α) :
    finiteLabelsDistinct (pointedPlaneMk x) ↔ Function.Injective x.2 := by
  constructor
  · intro h
    exact h x rfl
  · intro hx y heq
    have hxy := (pointedPlaneMk_eq_iff _ _).mp heq
    obtain ⟨f, hf, hmarks⟩ := hxy
    intro j₁ j₂ hj
    obtain ⟨i₁, hi₁, hm₁⟩ := hmarks j₁
    obtain ⟨i₂, hi₂, hm₂⟩ := hmarks j₂
    have hi : i₁ = i₂ := hx (hm₁.symm.trans (hj.trans hm₂))
    have hv : f (pointedPlaneNonRootVertex y j₁) = f (pointedPlaneNonRootVertex y j₂) :=
      Subtype.ext (hi₁.trans ((congrArg (nonRootDfsAddress x.1) hi).trans hi₂.symm))
    have ha : nonRootDfsAddress y.1 j₁ = nonRootDfsAddress y.1 j₂ :=
      congrArg Subtype.val (f.injective hv)
    exact nonRootDfsAddress_injective _ ha

private theorem isOpen_finiteLabelsDistinct_real :
    IsOpen {q : PointedEdgeMarkedPlaneTree ℝ | finiteLabelsDistinct q} := by
  have hset : {q : PointedEdgeMarkedPlaneTree ℝ | finiteLabelsDistinct q} =
      pointedPlaneMk '' {x : PointedPlaneRep ℝ | Function.Injective x.2} := by
    ext q
    constructor
    · intro hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨x, (finiteLabelsDistinct_mk x).mp hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (finiteLabelsDistinct_mk x).mpr hx
  rw [hset]
  apply pointedPlaneMk_isOpenMap
  rw [isOpen_sigma_iff]
  intro t
  rw [show (Sigma.mk t ⁻¹' {x : PointedPlaneRep ℝ | Function.Injective x.2}) =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {z : Fin (t.size - 1) → ℝ | z i ≠ z j} by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j hij heq => hij (h heq), fun h i j heq => by
      by_contra hij
      exact h i j hij heq⟩]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro hij
  exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- A uniform edge-order permutation assigns different ranks to different genuine edges. -/
theorem genuineLabelsDistinct_uniformEdgeOrderMarks (t : PlaneTree)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    GenuineLabelsDistinct (t.toLocallyFinite,
      fun u => uniformEdgeOrderMarks t π (u.map Nat.pred)) := by
  intro u v hu hv hpu hpv huv heq
  obtain ⟨a, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hpu
  obtain ⟨b, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hpv
  have ha : t.IsVertex a := (PlaneTree.present_toLocallyFinite t a).mp hpu
  have hb : t.IsVertex b := (PlaneTree.present_toLocallyFinite t b).mp hpv
  have han : a ≠ [] := by simpa [PlaneTree.positiveAddress] using hu
  have hbn : b ≠ [] := by simpa [PlaneTree.positiveAddress] using hv
  let i := pointedPlaneIndexOfVertex (⟨a, ha⟩ : t.Vertex) han
  let j := pointedPlaneIndexOfVertex (⟨b, hb⟩ : t.Vertex) hbn
  have hval : ((((π i).val + 1 : ℕ) : ℝ) / (t.size : ℝ)) =
      (((π j).val + 1 : ℕ) : ℝ) / (t.size : ℝ) := by
    rw [← uniformEdgeOrderMarks_nonRootDfsAddress,
      ← uniformEdgeOrderMarks_nonRootDfsAddress]
    dsimp only [i, j]
    erw [nonRootDfsAddress_pointedPlaneIndexOfVertex, nonRootDfsAddress_pointedPlaneIndexOfVertex]
    simpa [PlaneTree.positiveAddress, List.map_map, Function.comp_def] using heq
  have hn : (t.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.size_pos)
  have hdiv := (div_left_inj' hn).mp hval
  have hnat : (π i).val + 1 = (π j).val + 1 := by exact_mod_cast hdiv
  have hij : i = j := π.injective (Fin.ext (Nat.add_right_cancel hnat))
  have hai := nonRootDfsAddress_pointedPlaneIndexOfVertex (⟨a, ha⟩ : t.Vertex) han
  have hbj := nonRootDfsAddress_pointedPlaneIndexOfVertex (⟨b, hb⟩ : t.Vertex) hbn
  change nonRootDfsAddress t i = a at hai
  change nonRootDfsAddress t j = b at hbj
  have hab : a = b := hai.symm.trans ((congrArg _ hij).trans hbj)
  exact huv (congrArg PlaneTree.positiveAddress hab)

private theorem globalDistinct_forall_finite {x : EdgeMarkedTree ℝ} :
    pointedGenuineLabelsDistinct (pointedShape x) ↔
      ∀ k, finiteLabelsDistinct (pointedTruncate k (pointedShape x)) := by
  constructor
  · intro hx k
    rw [pointedTruncate_shape, pointedPlaneShape]
    apply (finiteLabelsDistinct_mk _).mpr
    intro i j hij
    by_contra hne
    have hpos : PlaneTree.positiveAddress (nonRootDfsAddress (truncate k x.1) i) ≠
        PlaneTree.positiveAddress (nonRootDfsAddress (truncate k x.1) j) := by
      intro heq
      apply hne
      apply nonRootDfsAddress_injective
      exact List.map_injective_iff.mpr (fun _ _ => Nat.succ.inj) heq
    have hni : nonRootDfsAddress (truncate k x.1) i ≠ [] := nonRootDfsAddress_ne_nil _ i
    have hnj : nonRootDfsAddress (truncate k x.1) j ≠ [] := nonRootDfsAddress_ne_nil _ j
    have hd := hx _ _ (by simpa [PlaneTree.positiveAddress] using hni)
      (by simpa [PlaneTree.positiveAddress] using hnj)
      ((pointed_isVertex_truncate_iff x.1 k _).mp
        ((PlaneTree.mem_vertices_iff _ _).mp
          (List.mem_of_mem_tail (nonRootDfsAddress_mem _ _))) |>.1)
      ((pointed_isVertex_truncate_iff x.1 k _).mp
        ((PlaneTree.mem_vertices_iff _ _).mp
          (List.mem_of_mem_tail (nonRootDfsAddress_mem _ _))) |>.1) hpos
    exact hd hij
  · intro hx u v hu hv hpu hpv huv heq
    let k := max u.length v.length
    let a := u.map Nat.pred
    let b := v.map Nat.pred
    have hua : (truncate k x.1).IsVertex a := by
      apply (pointed_isVertex_truncate_iff x.1 k a).mpr
      refine ⟨?_, by simp [a, k]⟩
      rwa [pointed_positiveAddress_map_pred_of_present hpu]
    have hvb : (truncate k x.1).IsVertex b := by
      apply (pointed_isVertex_truncate_iff x.1 k b).mpr
      refine ⟨?_, by simp [b, k]⟩
      rwa [pointed_positiveAddress_map_pred_of_present hpv]
    have han : a ≠ [] := by simpa [a, PlaneTree.positiveAddress] using hu
    have hbn : b ≠ [] := by simpa [b, PlaneTree.positiveAddress] using hv
    let i := pointedPlaneIndexOfVertex (⟨a, hua⟩ : (truncate k x.1).Vertex) han
    let j := pointedPlaneIndexOfVertex (⟨b, hvb⟩ : (truncate k x.1).Vertex) hbn
    have hk := (finiteLabelsDistinct_mk _).mp (hx k)
    change Function.Injective (planeEdgeMarkVector (truncate k x.1)
      (fun u => x.2 (PlaneTree.positiveAddress u))) at hk
    have hm : planeEdgeMarkVector (truncate k x.1)
        (fun u => x.2 (PlaneTree.positiveAddress u)) i =
        planeEdgeMarkVector (truncate k x.1)
          (fun u => x.2 (PlaneTree.positiveAddress u)) j := by
      simp only [planeEdgeMarkVector]
      dsimp only [i, j]
      erw [nonRootDfsAddress_pointedPlaneIndexOfVertex, nonRootDfsAddress_pointedPlaneIndexOfVertex]
      simpa only [a, b, pointed_positiveAddress_map_pred_of_present hpu,
        pointed_positiveAddress_map_pred_of_present hpv] using heq
    have hij := hk hm
    have ha := nonRootDfsAddress_pointedPlaneIndexOfVertex (⟨a, hua⟩ : (truncate k x.1).Vertex) han
    have hb := nonRootDfsAddress_pointedPlaneIndexOfVertex (⟨b, hvb⟩ : (truncate k x.1).Vertex) hbn
    change nonRootDfsAddress (truncate k x.1) i = a at ha
    change nonRootDfsAddress (truncate k x.1) j = b at hb
    have hab : a = b := ha.symm.trans ((congrArg _ hij).trans hb)
    exact huv (by simpa only [a, b, pointed_positiveAddress_map_pred_of_present hpu,
      pointed_positiveAddress_map_pred_of_present hpv] using congrArg PlaneTree.positiveAddress hab)

/-- Genuine-label distinctness is Borel measurable on pointed real-marked locally finite trees. -/
theorem measurableSet_pointedGenuineLabelsDistinct :
    MeasurableSet {q : PointedEdgeMarkedTree ℝ | pointedGenuineLabelsDistinct q} := by
  have hset : {q : PointedEdgeMarkedTree ℝ | pointedGenuineLabelsDistinct q} =
      ⋂ k, pointedTruncate k ⁻¹' {q | finiteLabelsDistinct q} := by
    ext q
    refine Quotient.inductionOn q ?_
    intro x
    constructor
    · intro hx
      exact Set.mem_iInter.mpr fun k => (globalDistinct_forall_finite.mp hx) k
    · intro hx
      apply globalDistinct_forall_finite.mpr
      exact fun k => Set.mem_iInter.mp hx k
  rw [hset]
  apply MeasurableSet.iInter
  intro k
  exact isOpen_finiteLabelsDistinct_real.measurableSet.preimage
    (continuous_pointedTruncate k).measurable

/-- Raw genuine-label distinctness after positive-address reindexing is Borel measurable. -/
theorem measurableSet_genuineLabelsDistinct_mapPred (T : Tree) :
    MeasurableSet {ℓ : EdgeMarks ℝ | GenuineLabelsDistinct (T, fun u => ℓ (u.map Nat.pred))} := by
  change MeasurableSet ((fun ℓ : EdgeMarks ℝ =>
    pointedShape (T, fun u => ℓ (u.map Nat.pred))) ⁻¹'
      {q | pointedGenuineLabelsDistinct q})
  apply measurableSet_pointedGenuineLabelsDistinct.preimage
  apply measurable_pointedShape.comp
  apply Measurable.prodMk measurable_const
  exact measurable_pi_iff.mpr fun u => measurable_pi_iff.mp measurable_id (u.map Nat.pred)

end BGW.Spine

end
