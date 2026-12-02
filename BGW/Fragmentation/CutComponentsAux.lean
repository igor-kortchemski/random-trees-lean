/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.FiniteCuts

import Mathlib.Topology.Connected.LocallyPathConnected

/-!
Proof-only topology lemmas for finite-prefix cut components. Geodesic balls are
path-connected, finite real-tree spans are locally path-connected, and connected components
of a finite cut span are measurable as relatively open subsets of their compact span.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology

namespace BGW.Fragmentation.CutComponentsAux

open BGW.ContinuumTrees.RealTree
open BGW.Fragmentation.FiniteCuts
open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

private theorem isPathConnected_ball_of_exists_isSegment
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (a : X) (r : ℝ) (hr : 0 < r) :
    IsPathConnected (Metric.ball a r) := by
  refine ⟨a, Metric.mem_ball_self hr, ?_⟩
  intro b hb
  obtain ⟨γ, hγ⟩ := hseg a b
  apply JoinedIn.ofLine (f := fun t ↦ γ (dist a b * t))
  · exact hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn (by
      intro t ht
      exact ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩)
  · simpa using hγ.1
  · simpa using hγ.2.1
  · rintro _ ⟨t, ht, rfl⟩
    have hdist : dist a (γ (dist a b * t)) = dist a b * t := by
      calc
        dist a (γ (dist a b * t)) = dist (γ 0) (γ (dist a b * t)) := by rw [hγ.1]
        _ = |0 - dist a b * t| := hγ.2.2 0 (by simp)
          (dist a b * t) (by
            exact ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩)
        _ = dist a b * t := by simp [abs_of_nonneg (mul_nonneg dist_nonneg ht.1)]
    change dist (γ (dist a b * t)) a < r
    rw [dist_comm, hdist]
    have hab : dist a b < r := by simpa [dist_comm] using hb
    exact lt_of_le_of_lt (mul_le_of_le_one_right dist_nonneg ht.2) hab

private theorem locallyPathConnectedSpace_of_exists_isSegment
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) : LocallyPathConnectedSpace X :=
  LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball)
    (isPathConnected_ball_of_exists_isSegment hseg)

private theorem locallyPathConnectedSpace_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) :
    LocallyPathConnectedSpace ↥(span x) := by
  let htree := isRealTree_span h4 hseg x
  exact locallyPathConnectedSpace_of_exists_isSegment (fun a b ↦ (htree a b).1)

private theorem image_connectedComponentIn_subtype {S F : Set X} (hFS : F ⊆ S) {a : X}
    (ha : a ∈ F) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' F) (⟨a, hFS ha⟩ : S) =
      connectedComponentIn F a := by
  apply Subset.antisymm
  · have hsub := continuous_subtype_val.continuousOn.image_connectedComponentIn_subset
      (s := Subtype.val ⁻¹' F) (a := (⟨a, hFS ha⟩ : S)) ha
    simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hFS] using hsub
  · intro y hy
    have hyF := connectedComponentIn_subset F a hy
    let G : Set S := Subtype.val ⁻¹' connectedComponentIn F a
    have hG : IsPreconnected G := by
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [show Subtype.val '' G = connectedComponentIn F a by
        dsimp only [G]
        rw [Subtype.image_preimage_coe, inter_eq_right.mpr
          (fun y hy ↦ hFS (connectedComponentIn_subset F a hy))]]
      exact isPreconnected_connectedComponentIn
    have hGsub : G ⊆ Subtype.val ⁻¹' F := fun z hz ↦ connectedComponentIn_subset F a hz
    have haG : (⟨a, hFS ha⟩ : S) ∈ G := mem_connectedComponentIn ha
    have hmem := hG.subset_connectedComponentIn haG hGsub
      (show (⟨y, hFS hyF⟩ : S) ∈ G from hy)
    exact ⟨⟨y, hFS hyF⟩, hmem, rfl⟩

private theorem measurableSet_cutComponent [MeasurableSpace X] [OpensMeasurableSpace X]
    {n : ℕ} (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : Fin (n + 1) → X) (C : CutFamily (distanceMatrix (n + 1) x)) (a : X)
    (ha : a ∈ cutSpan h4 hseg x C) :
    MeasurableSet (connectedComponentIn (cutSpan h4 hseg x C) a) := by
  let S := span x
  let F := cutSpan h4 hseg x C
  have hFS : F ⊆ S := cutSpan_subset_span h4 hseg x C
  let _ := locallyPathConnectedSpace_span h4 hseg x
  have hCuts : IsClosed (Subtype.val ⁻¹' cutSet h4 hseg x C : Set S) :=
    (finite_cutSet h4 hseg x C).isClosed.preimage continuous_subtype_val
  have hFopen : IsOpen (Subtype.val ⁻¹' F : Set S) := by
    rw [show Subtype.val ⁻¹' F = (Subtype.val ⁻¹' cutSet h4 hseg x C : Set S)ᶜ by
      ext z
      simp only [F, cutSpan, mem_preimage, mem_compl_iff, mem_sdiff, Subtype.coe_prop,
        true_and]]
    exact hCuts.isOpen_compl
  have hcomp : IsOpen (connectedComponentIn (Subtype.val ⁻¹' F)
      (⟨a, hFS ha⟩ : S)) := hFopen.connectedComponentIn
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hcomp
  rw [← image_connectedComponentIn_subtype hFS ha, ← hpre, Subtype.image_preimage_coe]
  exact (isCompact_span h4 hseg x).isClosed.measurableSet.inter hU.measurableSet

end BGW.Fragmentation.CutComponentsAux
