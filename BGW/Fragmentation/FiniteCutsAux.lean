/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.ReducedTree
public import Mathlib.Topology.Connected.PathConnected

/-!
Auxiliary four-point geometry for deterministic finite cuts.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.Fragmentation.FiniteCuts

open BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure

/-- The projection to a prefix span is at stick length from its new sample. -/
theorem dist_projection_newSample {X : Type*} [MetricSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (i : Fin n) :
    dist (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ) =
      stickLength (distanceMatrix (n + 1) x) i := by
  rw [dist_comm, dist_spanProjection, ← stickLength_distanceMatrix h4 hseg]

/-- Root-radial distance formula for a point of a segment in a four-point space. -/
theorem dist_of_mem_segment {X : Type*} [MetricSpace X] (h4 : FourPoint X) {a b c y : X}
    (hc : c ∈ segment a b) :
    dist c y = dist a c + dist a y -
      2 * min (dist a c) (Metric.gromovProduct a b y) := by
  rw [mem_segment_iff] at hc
  have h := h4 c y a b
  rw [dist_comm c a, dist_comm y b, dist_comm y a] at h
  by_cases hg : dist a c ≤ Metric.gromovProduct a b y
  · rw [min_eq_left hg]
    have hmax : max (dist a c + dist b y) (dist c b + dist a y) = dist c b + dist a y := by
      apply max_eq_right
      simp only [Metric.gromovProduct_eq] at hg
      linarith [hc]
    rw [hmax] at h
    have ht := dist_triangle a c y
    linarith
  · have hg' : Metric.gromovProduct a b y ≤ dist a c := le_of_not_ge hg
    rw [min_eq_right hg']
    simp only [Metric.gromovProduct_eq]
    have hmax : max (dist a c + dist b y) (dist c b + dist a y) = dist a c + dist b y := by
      apply max_eq_left
      simp only [Metric.gromovProduct_eq] at hg'
      linarith [hc]
    rw [hmax] at h
    have ht := dist_triangle b c y
    rw [dist_comm b c] at ht
    linarith

/-- Three distance coordinates determine a point of the real line affinely. -/
theorem eq_affine_of_dist_real {p q z L u : ℝ} (hL : 0 < L)
    (hpz : dist p z = L) (hp : dist p q = L - u) (hz : dist z q = u) :
    q = p + ((L - u) / L) * (z - p) := by
  simp only [Real.dist_eq] at hp hz hpz
  rcases abs_cases (p - q) with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
    rcases abs_cases (z - q) with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
    rcases abs_cases (p - z) with ⟨h₃, h₃'⟩ | ⟨h₃, h₃'⟩
  all_goals rw [h₁] at hp
  all_goals rw [h₂] at hz
  all_goals rw [h₃] at hpz
  all_goals field_simp [hL.ne']
  all_goals ring_nf at *
  all_goals nlinarith

/-- An uncut sampled segment supplies a path in the corresponding set difference. -/
theorem joinedIn_of_forall_not_mem_segment {X : Type*} [MetricSpace X] {S T : Set X} {a b : X}
    (h4 : FourPoint X) (hseg : ∀ c d : X, ∃ γ, IsSegment c d γ)
    (hs : segment a b ⊆ S) (hT : ∀ z ∈ T, z ∉ segment a b) : JoinedIn (S \ T) a b := by
  obtain ⟨γ, hγ⟩ := hseg a b
  apply JoinedIn.ofLine (f := fun t ↦ γ (dist a b * t))
  · exact hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn (by
      intro t ht
      exact ⟨mul_nonneg dist_nonneg ht.1, by
        simpa using mul_le_mul_of_nonneg_left ht.2 dist_nonneg⟩)
  · simpa using hγ.1
  · simpa using hγ.2.1
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : dist a b * t ∈ Icc 0 (dist a b) := by
      exact ⟨mul_nonneg dist_nonneg ht.1, by
        simpa using mul_le_mul_of_nonneg_left ht.2 dist_nonneg⟩
    refine ⟨hs ?_, fun hz ↦ hT _ hz ?_⟩
    · rw [segment_eq_image h4 hγ]
      exact ⟨_, ht', rfl⟩
    · rw [segment_eq_image h4 hγ]
      exact ⟨_, ht', rfl⟩

/-- Every point of a deleted sampled segment obstructs a joining path. -/
theorem not_mem_of_joinedIn_diff {X : Type*} [MetricSpace X] {S T : Set X} {a b z : X}
    (h4 : FourPoint X) (hseg : ∀ c d : X, ∃ γ, IsSegment c d γ)
    (h : JoinedIn (S \ T) a b) (hz : z ∈ segment a b) : z ∉ T := by
  intro hzT
  obtain ⟨γ, hγ⟩ := hseg a b
  let p := h.somePath
  rw [segment_eq_image h4 hγ] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨t, ht, he⟩ := mem_image_of_isSegment h4 hγ p.continuous_extend.continuousOn
    p.extend_zero p.extend_one ha
  have hp := h.somePath_mem ⟨t, ht⟩
  change p ⟨t, ht⟩ ∈ S \ T at hp
  rw [← p.extend_extends' ⟨t, ht⟩, he] at hp
  exact hp.2 hzT

/-- Joining in a set implies membership in its connected component. -/
theorem mem_connectedComponentIn_of_joinedIn {X : Type*} [TopologicalSpace X]
    {F : Set X} {a b : X} (h : JoinedIn F a b) : b ∈ connectedComponentIn F a := by
  let p := h.somePath
  have hpre : IsPreconnected (p.extend '' Icc 0 1) :=
    isPreconnected_Icc.image p.extend p.continuous_extend.continuousOn
  have hsub : p.extend '' Icc 0 1 ⊆ F := by
    rintro _ ⟨t, ht, rfl⟩
    rw [p.extend_extends' ⟨t, ht⟩]
    exact h.somePath_mem ⟨t, ht⟩
  have ha : a ∈ p.extend '' Icc 0 1 := ⟨0, left_mem_Icc.mpr zero_le_one, p.extend_zero⟩
  exact hpre.subset_connectedComponentIn ha hsub ⟨1, right_mem_Icc.mpr zero_le_one, p.extend_one⟩

/-- A deleted point of a segment separates its endpoints' connected components. -/
theorem not_mem_connectedComponentIn_diff {X : Type*} [MetricSpace X] {S T : Set X} {a b z : X}
    (h4 : FourPoint X) (hz : z ∈ segment a b) (hzT : z ∈ T)
    (hb : b ∈ connectedComponentIn (S \ T) a) : False := by
  have hbF := connectedComponentIn_subset (S \ T) a hb
  have haF := connectedComponentIn_nonempty_iff.mp ⟨b, hb⟩
  have hsub : S \ T ⊆ ({z} : Set X)ᶜ := by
    intro p hp hpe
    subst p
    exact hp.2 hzT
  have hb' := connectedComponentIn_mono a hsub hb
  have ha' := connectedComponentIn_nonempty_iff.mp ⟨b, hb'⟩
  have hane : a ≠ z := fun h ↦ haF.2 (h ▸ hzT)
  have hbne : b ≠ z := fun h ↦ hbF.2 (h ▸ hzT)
  let O₁ : Set X := {p | 0 < Metric.gromovProduct z a p}
  let O₂ : Set X := {p | p ≠ z ∧ Metric.gromovProduct z a p = 0}
  have hO₁ : IsOpen O₁ := isOpen_lt continuous_const (continuous_gromovProduct z a)
  have hO₂ : IsOpen O₂ := isOpen_gromovProduct_eq_zero h4 z a
  have hcover : connectedComponentIn ({z} : Set X)ᶜ a ⊆ O₁ ∪ O₂ := by
    intro p hp
    by_cases hg : Metric.gromovProduct z a p = 0
    · exact Or.inr ⟨connectedComponentIn_subset _ _ hp, hg⟩
    · exact Or.inl (lt_of_le_of_ne (Metric.gromovProduct_nonneg z a p) (Ne.symm hg))
  have ha : a ∈ connectedComponentIn ({z} : Set X)ᶜ a ∩ O₁ := by
    refine ⟨mem_connectedComponentIn ha', ?_⟩
    change 0 < Metric.gromovProduct z a a
    rw [Metric.gromovProduct_self]
    exact dist_pos.mpr (Ne.symm hane)
  have hb'' : b ∈ connectedComponentIn ({z} : Set X)ᶜ a ∩ O₂ := by
    exact ⟨hb', hbne, mem_segment_iff_gromovProduct_eq_zero.mp hz⟩
  obtain ⟨p, -, hp₁, hp₂⟩ := isPreconnected_connectedComponentIn O₁ O₂ hO₁ hO₂ hcover
    ⟨a, ha⟩ ⟨b, hb''⟩
  change 0 < Metric.gromovProduct z a p at hp₁
  change p ≠ z ∧ Metric.gromovProduct z a p = 0 at hp₂
  rw [hp₂.2] at hp₁
  exact lt_irrefl _ hp₁

end BGW.Fragmentation.FiniteCuts
