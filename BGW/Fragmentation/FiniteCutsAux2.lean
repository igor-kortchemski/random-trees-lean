/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.ReducedTree

/-!
Metric and finite-set lemmas for the realization of deterministic finite cuts.
-/

@[expose] public section

open Set

namespace BGW.Fragmentation.FiniteCuts

open BGW.ContinuumTrees.RealTree

/-- The radial distance formula vanishes exactly when the radial and offset coordinates agree. -/
theorem radialDistance_eq_zero_iff {a r v u : ℝ} (hg : (a + r - v) / 2 ≤ r) :
    (a - u) + r - 2 * min (a - u) ((a + r - v) / 2) = 0 ↔ a - u = r ∧ u = v := by
  constructor
  · intro hz
    have hm₁ := min_le_left (a - u) ((a + r - v) / 2)
    have hm₂ := min_le_right (a - u) ((a + r - v) / 2)
    have hr : a - u = r := by
      linarith
    have hgr : a - u ≤ (a + r - v) / 2 := by
      linarith
    exact ⟨hr, by linarith⟩
  · rintro ⟨hr, hs⟩
    have he : (a + r - v) / 2 = a - u := by
      rw [← hr, ← hs]
      ring
    rw [he, min_self, ← hr]
    ring

/-- If the radial and offset coordinates agree at a sample, strict avoidance is impossible. -/
theorem not_lt_radialDistance_of_eq {X : Type*} [MetricSpace X] {a b i j : X} {u : ℝ}
    (hr : dist a b - u = dist a i) (hu : u = dist b i) :
    ¬ dist i j < dist a b - u + dist a j -
      2 * min (dist a b - u) ((dist a b + dist a j - dist b j) / 2) := by
  intro h
  by_cases hg : (dist a b + dist a j - dist b j) / 2 ≤
      dist a b - u
  · rw [min_eq_right hg] at h
    have ht := dist_triangle b i j
    linarith
  · have hg' : dist a b - u ≤
        (dist a b + dist a j - dist b j) / 2 :=
      le_of_not_ge hg
    rw [min_eq_left hg'] at h
    have ht := dist_triangle a i j
    linarith

/-- The offset coordinate of a point on a segment belongs to its parameter interval. -/
theorem sub_offset_mem_Icc {L u : ℝ} (hu : 0 ≤ u) (hL : u ≤ L) :
    L - u ∈ Icc 0 L :=
  ⟨sub_nonneg.mpr hL, sub_le_self _ hu⟩

/-- A point selected at a parameter in the segment interval lies on the segment. -/
theorem choose_mem_segment {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    {p z : X} (h : ∃ γ, IsSegment p z γ) {t : ℝ} (ht : t ∈ Icc 0 (dist p z)) :
    Classical.choose h t ∈ segment p z := by
  rw [segment_eq_image h4 (Classical.choose_spec h)]
  exact ⟨t, ht, rfl⟩

/-- Distance to the right endpoint at an offset from that endpoint. -/
theorem dist_choose_of_offset {X : Type*} [MetricSpace X] {p z : X}
    (h : ∃ γ, IsSegment p z γ) {u : ℝ} (hu : dist p z - u ∈ Icc 0 (dist p z)) :
    dist z (Classical.choose h (dist p z - u)) = u := by
  rw [dist_comm, (Classical.choose_spec h).dist_right hu]
  ring

/-- A finite indexed collection of finite sets has finitely many images under indexed maps. -/
theorem finite_setOf_exists_mem {ι X : Type*} [Finite ι] {α : ι → Type*}
    (C : ∀ i, Finset (α i)) (f : ∀ i, α i → X) :
    {z | ∃ i, ∃ c ∈ C i, z = f i c}.Finite := by
  let _ (i : ι) : Finite {c : α i // c ∈ C i} := (C i).finite_toSet.to_subtype
  let g : (Σ i, {c : α i // c ∈ C i}) → X := fun z ↦ f z.1 z.2.1
  have heq : {z | ∃ i, ∃ c ∈ C i, z = f i c} = Set.range g := by
    ext z
    constructor
    · rintro ⟨i, c, hc, rfl⟩
      exact ⟨⟨i, c, hc⟩, rfl⟩
    · rintro ⟨⟨i, c, hc⟩, rfl⟩
      exact ⟨i, c, hc, rfl⟩
  rw [heq]
  exact Set.finite_range g

end BGW.Fragmentation.FiniteCuts
