/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Skeleton

/-!
# Branchpoints and the length measure for the Brownian cut rain

In a separable real tree, each branchpoint is determined by three points of a countable dense
set. Removing the branchpoints from the library skeleton therefore preserves its length measure.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped MeasureTheory

namespace BGW.ContinuumTrees.RealTree

variable {X : Type*} [MetricSpace X]

private theorem components_eq_of_not_mem_segment (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    {x : X} {a b : ↥(({x} : Set X)ᶜ)} (hx : x ∉ segment (a : X) (b : X)) :
    ConnectedComponents.mk a = ConnectedComponents.mk b := by
  obtain ⟨γ, hγ⟩ := hseg a b
  have hpre : IsPreconnected (segment (a : X) (b : X)) := by
    rw [segment_eq_image h4 hγ]
    exact isPreconnected_Icc.image γ hγ.continuousOn
  have hsubset : segment (a : X) (b : X) ⊆ ({x} : Set X)ᶜ := by
    intro p hp
    simpa using fun h : p = x ↦ hx (h ▸ hp)
  have hb := hpre.subset_connectedComponentIn (left_mem_segment _ _) hsubset
    (right_mem_segment (a : X) (b : X))
  rw [connectedComponentIn_eq_image a.property] at hb
  obtain ⟨c, hc, hcb⟩ := hb
  have hcb' : c = b := Subtype.ext hcb
  exact (ConnectedComponents.coe_eq_coe'.mpr (hcb' ▸ hc)).symm

private theorem exists_dense_component_rep (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    {D : Set X} (hD : Dense D) {x : X} (C : ConnectedComponents ↥(({x} : Set X)ᶜ)) :
    ∃ a : ↥(({x} : Set X)ᶜ), (a : X) ∈ D ∧ ConnectedComponents.mk a = C := by
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe C
  let U : Set X := {b | 0 < gromovProduct x (a : X) b}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_gromovProduct x a)
  have ha : (a : X) ∈ U := by
    have hax : (a : X) ≠ x := a.property
    simpa only [U, mem_ofPred_eq, gromovProduct_self] using dist_pos.mpr hax.symm
  obtain ⟨b, hbD, hbU⟩ := hD.exists_mem_open hU ⟨a, ha⟩
  have hb : 0 < gromovProduct x (a : X) b := hbU
  have hbx : b ≠ x := by
    rintro rfl
    simp at hb
  refine ⟨⟨b, by simpa using hbx⟩, hbD, ?_⟩
  symm
  apply components_eq_of_not_mem_segment h4 hseg
  exact fun hx ↦ hb.ne' (mem_segment_iff_gromovProduct_eq_zero.mp hx)

private theorem triple_segment_subsingleton (h4 : FourPoint X) (a b c : X) :
    (segment a b ∩ segment b c ∩ segment c a).Subsingleton := by
  intro x hx y hy
  simp only [mem_inter_iff, mem_segment_iff] at hx hy
  obtain ⟨⟨habx, hbcx⟩, hcax⟩ := hx
  obtain ⟨⟨haby, hbcy⟩, hcay⟩ := hy
  simp only [dist_comm x a, dist_comm x b, dist_comm x c] at habx hbcx hcax
  simp only [dist_comm y a, dist_comm y b, dist_comm y c] at haby hbcy hcay
  have hax : dist a x = dist a y := by linarith only [habx, hbcx, hcax, haby, hbcy, hcay]
  have hbx : dist b x = dist b y := by linarith only [habx, hbcx, hcax, haby, hbcy, hcay]
  have h := h4 a b x y
  rw [← hax, ← hbx, max_self, habx] at h
  exact dist_le_zero.mp (by linarith)

private theorem countable_branchpoints [TopologicalSpace.SeparableSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ) :
    {x : X | 3 ≤ degree x}.Countable := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDc.to_subtype
  let S : D × D × D → Set X := fun a ↦
    segment (a.1 : X) (a.2.1 : X) ∩ segment (a.2.1 : X) (a.2.2 : X) ∩
      segment (a.2.2 : X) (a.1 : X)
  have hSc : (⋃ a, S a).Countable :=
    countable_iUnion fun a ↦ (triple_segment_subsingleton h4 _ _ _).countable
  refine hSc.mono ?_
  intro x hx
  have hcard : 3 ≤ ENat.card (ConnectedComponents ↥(({x} : Set X)ᶜ)) := hx
  have : Nontrivial (ConnectedComponents ↥(({x} : Set X)ᶜ)) :=
    (ENat.one_lt_card_iff_nontrivial _).mp ((by decide : (1 : ℕ∞) < 3).trans_le hcard)
  obtain ⟨A, B, hAB⟩ := exists_pair_ne (ConnectedComponents ↥(({x} : Set X)ᶜ))
  obtain ⟨C, hCA, hCB⟩ := ENat.exists_ne_ne_of_three_le hcard A B
  obtain ⟨a, haD, ha⟩ := exists_dense_component_rep h4 hseg hD A
  obtain ⟨b, hbD, hb⟩ := exists_dense_component_rep h4 hseg hD B
  obtain ⟨c, hcD, hc⟩ := exists_dense_component_rep h4 hseg hD C
  refine mem_iUnion.mpr ⟨(⟨a, haD⟩, ⟨b, hbD⟩, ⟨c, hcD⟩), ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra hab
    exact hAB (ha.symm.trans ((components_eq_of_not_mem_segment h4 hseg hab).trans hb))
  · by_contra hbc
    exact hCB.symm (hb.symm.trans ((components_eq_of_not_mem_segment h4 hseg hbc).trans hc))
  · by_contra hca
    exact hCA (hc.symm.trans ((components_eq_of_not_mem_segment h4 hseg hca).trans ha))

private theorem skeleton_sdiff_branchpoints (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ) :
    skeleton X \ {x : X | 3 ≤ degree x} = {x : X | degree x = 2} := by
  ext x
  change (x ∈ skeleton X ∧ ¬ 3 ≤ degree x) ↔ degree x = 2
  constructor
  · rintro ⟨hx, hbranch⟩
    have htwo := two_le_degree_of_mem_skeleton h4 x hx
    by_contra hne
    have hthree := Order.succ_le_of_lt (lt_of_le_of_ne htwo (fun h ↦ hne h.symm))
    apply hbranch
    norm_num at hthree ⊢
    exact hthree
  · intro hx
    refine ⟨mem_skeleton_iff.mpr ?_, by rw [hx]; decide⟩
    intro hleaf
    rcases subsingleton_or_nontrivial X with h | h
    · have hzero := degree_eq_zero_of_subsingleton x
      rw [hx] at hzero
      norm_num at hzero
    · have hone := (isLeaf_iff_degree_eq_one h4 hseg x).mp hleaf
      rw [hx] at hone
      norm_num at hone

/-- In a separable real tree, length is one-dimensional Hausdorff measure restricted to the
degree-two skeleton of [KortchemskiThevenin2023] (line 341).
Branchpoints have zero length by countability, as required for the cut rain. -/
theorem lengthMeasure_eq_restrict_degree_two [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ) :
    lengthMeasure X = (μH[1] : Measure X).restrict {x : X | degree x = 2} := by
  have : NullSingletonClass (μH[1] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X zero_lt_one
  rw [lengthMeasure, ← skeleton_sdiff_branchpoints h4 hseg]
  apply Measure.restrict_congr_set
  filter_upwards [(countable_branchpoints h4 hseg).ae_notMem (μH[1] : Measure X)] with x hx
  exact propext ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩

end BGW.ContinuumTrees.RealTree
