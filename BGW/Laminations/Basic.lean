/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Disk geometry and total closure coding

This module defines boundary-parametrized chords in the closed unit disk, noncrossing chord
families, and the associated compact sets. The total coding map adds a degenerate chord at time
zero and takes closure, so it also handles the empty relation.

Source: Kortchemski, *Random stable laminations of the disk* (arXiv:1106.0271), Definition 2.2
and the paragraph after Remark 2.3.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations

/-- The closed Euclidean unit disk, as a subtype of the complex plane. -/
abbrev ClosedDisk := Metric.closedBall (0 : ℂ) 1

/-- The boundary point at time `t`, parametrized clockwise by `exp (-2π i t)`. -/
noncomputable def boundaryPoint (t : unitInterval) : ClosedDisk :=
  ⟨Complex.exp (-2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)), by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
    simp⟩

/-- Times zero and one parametrize the same boundary point. -/
theorem boundaryPoint_zero_eq_one : boundaryPoint 0 = boundaryPoint 1 := by
  apply Subtype.ext
  norm_num [boundaryPoint]
  symm
  rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- The closed Euclidean chord joining two boundary times. -/
noncomputable def chord (s t : unitInterval) : Set ClosedDisk :=
  {z | (z : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ)}

/-- Every chord is nonempty. -/
theorem nonempty_chord (s t : unitInterval) : (chord s t).Nonempty :=
  ⟨boundaryPoint s, left_mem_segment ℝ _ _⟩

/-- Every chord is compact in the closed disk. -/
theorem isCompact_chord (s t : unitInterval) : IsCompact (chord s t) := by
  apply IsCompact.of_isClosed_subset isCompact_univ _ (subset_univ _)
  apply IsClosed.preimage continuous_subtype_val
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

/-- The chord with its affine interior described by the open segment; a degenerate chord remains
one point, consistently with Mathlib's `openSegment_same`. -/
noncomputable def openChord (s t : unitInterval) : Set ClosedDisk :=
  {z | (z : ℂ) ∈ openSegment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ)}

/-- Two chord pairs either determine the same closed chord or have disjoint open chords. This
allows repeated chords and distinct chords sharing an endpoint, but excludes a transverse crossing
in the disk. -/
def NonCrossingPair (p q : unitInterval × unitInterval) : Prop :=
  chord p.1 p.2 = chord q.1 q.2 ∨
    Disjoint (openChord p.1 p.2) (openChord q.1 q.2)

/-- Every pair in a chord relation either repeats a chord or gives disjoint open chords. -/
def NonCrossingFamily (E : Set (unitInterval × unitInterval)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, NonCrossingPair p q

/-- A nonempty compact subset of the closed disk represented by the closure of the union of a
noncrossing chord family. Taking closure adds only limit chords, so this is equivalent to the source
definition as a closed union of noncrossing chords. The `NonemptyCompacts` carrier excludes the
empty lamination, and the boundary circle is not required. -/
def IsGeodesicLamination (K : NonemptyCompacts ClosedDisk) : Prop :=
  ∃ E : Set (unitInterval × unitInterval),
    NonCrossingFamily E ∧
      (K : Set ClosedDisk) = closure (⋃ p ∈ E, chord p.1 p.2)

/-- Geodesic laminations carry the subspace topology coming from the Hausdorff metric on nonempty
compact subsets of the disk. -/
abbrev Lamination := {K : NonemptyCompacts ClosedDisk // IsGeodesicLamination K}


private theorem norm_boundaryPoint (t : unitInterval) : ‖(boundaryPoint t : ℂ)‖ = 1 := by
  rw [boundaryPoint, Complex.norm_exp]
  simp

private def det2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private theorem continuous_boundaryPoint : Continuous (fun t => (boundaryPoint t : ℂ)) := by
  unfold boundaryPoint
  fun_prop

private noncomputable def circleD (r : (unitInterval × unitInterval) ×
    (unitInterval × unitInterval)) : ℝ :=
  det2 (boundaryPoint r.1.2 - boundaryPoint r.1.1)
    (boundaryPoint r.2.2 - boundaryPoint r.2.1)

private noncomputable def circleParam1 (r : (unitInterval × unitInterval) ×
    (unitInterval × unitInterval)) : ℝ :=
  det2 (boundaryPoint r.2.1 - boundaryPoint r.1.1)
    (boundaryPoint r.2.2 - boundaryPoint r.2.1) / circleD r

private noncomputable def circleParam2 (r : (unitInterval × unitInterval) ×
    (unitInterval × unitInterval)) : ℝ :=
  det2 (boundaryPoint r.2.1 - boundaryPoint r.1.1)
    (boundaryPoint r.1.2 - boundaryPoint r.1.1) / circleD r

private theorem circleParam_inter (r : (unitInterval × unitInterval) ×
    (unitInterval × unitInterval)) (hr : circleD r ≠ 0) :
    (1 - circleParam1 r) • (boundaryPoint r.1.1 : ℂ) +
        circleParam1 r • (boundaryPoint r.1.2 : ℂ) =
      (1 - circleParam2 r) • (boundaryPoint r.2.1 : ℂ) +
        circleParam2 r • (boundaryPoint r.2.2 : ℂ) := by
  have hA : circleParam1 r * circleD r =
      det2 (boundaryPoint r.2.1 - boundaryPoint r.1.1)
        (boundaryPoint r.2.2 - boundaryPoint r.2.1) := by
    exact div_mul_cancel₀ _ hr
  have hB : circleParam2 r * circleD r =
      det2 (boundaryPoint r.2.1 - boundaryPoint r.1.1)
        (boundaryPoint r.1.2 - boundaryPoint r.1.1) := by
    exact div_mul_cancel₀ _ hr
  apply Complex.ext
  · simp
    apply mul_left_cancel₀ hr
    dsimp [circleD, det2] at hA hB ⊢
    linear_combination
      ((boundaryPoint r.1.2 : ℂ).re - (boundaryPoint r.1.1 : ℂ).re) * hA -
        ((boundaryPoint r.2.2 : ℂ).re - (boundaryPoint r.2.1 : ℂ).re) * hB
  · simp
    apply mul_left_cancel₀ hr
    dsimp [circleD, det2] at hA hB ⊢
    linear_combination
      ((boundaryPoint r.1.2 : ℂ).im - (boundaryPoint r.1.1 : ℂ).im) * hA -
        ((boundaryPoint r.2.2 : ℂ).im - (boundaryPoint r.2.1 : ℂ).im) * hB

private theorem endpoint_mem_segment_of_norm_one {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : c ∈ segment ℝ a b) : c = a ∨ c = b := by
  rcases h with ⟨u, v, hu, hv, huv, rfl⟩
  rcases hu.eq_or_lt with hu0 | hu0
  · right
    have hv1 : v = 1 := by linarith
    rw [← hu0, hv1]
    simp
  rcases hv.eq_or_lt with hv0 | hv0
  · left
    have hu1 : u = 1 := by linarith
    rw [← hv0, hu1]
    simp
  by_cases hab : a = b
  · left
    rw [← hab, ← add_smul, huv, one_smul]
  exfalso
  have hlt := norm_combo_lt_of_ne (le_of_eq ha) (le_of_eq hb) hab hu0 hv0 huv
  rw [hc] at hlt
  exact lt_irrefl 1 hlt


private theorem parallel_of_det2_eq_zero {u v : ℂ} (hu : u ≠ 0)
    (h : det2 u v = 0) : ∃ a : ℝ, v = a • u := by
  by_cases hur : u.re = 0
  · have hui : u.im ≠ 0 := by
      intro hi
      apply hu
      apply Complex.ext <;> simp [hur, hi]
    refine ⟨v.im / u.im, ?_⟩
    apply Complex.ext
    · dsimp [det2] at h
      simp only [hur, zero_mul, zero_sub] at h
      have hv : u.im * v.re = 0 := by linarith
      simpa [hur] using (mul_eq_zero.mp hv).resolve_left hui
    · simp only [Complex.smul_im, smul_eq_mul]
      field_simp [hui]
  · refine ⟨v.re / u.re, ?_⟩
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]
      field_simp [hur]
    · simp only [Complex.smul_im, smul_eq_mul]
      dsimp [det2] at h
      field_simp [hur]
      nlinarith

private theorem endpoint_on_line_of_norm_one {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {u : ℝ}
    (hline : c = a + u • (b - a)) : c = a ∨ c = b := by
  by_cases hab0 : a = b
  · subst b
    simp at hline
    exact Or.inl hline
  have ha' : Complex.normSq a = 1 := by
    rw [Complex.normSq_eq_norm_sq, ha]
    norm_num
  have hb' : Complex.normSq b = 1 := by
    rw [Complex.normSq_eq_norm_sq, hb]
    norm_num
  have hc' : Complex.normSq c = 1 := by
    rw [Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [hline] at hc'
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at ha' hb' hc'
  have hproduct : (u * (u - 1)) *
      ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) = 0 := by
    linear_combination hc' - u * hb' + (u - 1) * ha' 
  have hu : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := by
    by_contra hzero
    have hbr : b.re - a.re = 0 := by nlinarith [sq_nonneg (b.re - a.re)]
    have hbi : b.im - a.im = 0 := by nlinarith [sq_nonneg (b.im - a.im)]
    apply hab0
    apply Complex.ext <;> linarith
  have hu0 : u * (u - 1) = 0 := (mul_eq_zero.mp hproduct).resolve_right hu
  rcases mul_eq_zero.mp hu0 with hu0 | hu0
  · left
    rw [hu0] at hline
    simpa using hline
  · right
    have hu1 : u = 1 := by linarith
    rw [hu1] at hline
    simpa using hline

private theorem combo_eq_add_smul (x y : ℂ) (r : ℝ) :
    (1 - r) • x + r • y = x + r • (y - x) := by module

private theorem chord_eq_of_intersection_det_zero
    (p q : unitInterval × unitInterval) {s t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hinter : (1 - s) • (boundaryPoint p.1 : ℂ) + s • (boundaryPoint p.2 : ℂ) =
      (1 - t) • (boundaryPoint q.1 : ℂ) + t • (boundaryPoint q.2 : ℂ))
    (hD : det2 (boundaryPoint p.2 - boundaryPoint p.1)
      (boundaryPoint q.2 - boundaryPoint q.1) = 0) :
    chord p.1 p.2 = chord q.1 q.2 := by
  by_cases hab : (boundaryPoint p.1 : ℂ) = boundaryPoint p.2
  · have hcd : (boundaryPoint q.1 : ℂ) = boundaryPoint q.2 := by
      by_contra hne
      rcases hinter with hinter
      have hlt := norm_combo_lt_of_ne
        (le_of_eq (norm_boundaryPoint q.1)) (le_of_eq (norm_boundaryPoint q.2))
        hne (sub_pos.mpr ht1) ht (sub_add_cancel _ _)
      rw [← hinter] at hlt
      have hz : (1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2 =
          boundaryPoint p.1 := by rw [← hab]; module
      rw [hz, norm_boundaryPoint] at hlt
      exact lt_irrefl 1 hlt
    have hqp : boundaryPoint q.1 = boundaryPoint p.1 := by
      apply Subtype.ext
      calc
        (boundaryPoint q.1 : ℂ) = (1 - t) • (boundaryPoint q.1 : ℂ) +
            t • boundaryPoint q.2 := by rw [← hcd]; module
        _ = (1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2 := hinter.symm
        _ = boundaryPoint p.1 := by rw [← hab]; module
    have hqp2 : boundaryPoint q.2 = boundaryPoint p.2 := by
      apply Subtype.ext
      rw [← hcd, hqp, hab]
    ext z
    simp [chord, hab, hqp, hqp2]
  by_cases hcd : (boundaryPoint q.1 : ℂ) = boundaryPoint q.2
  · exfalso
    have hlt := norm_combo_lt_of_ne
      (le_of_eq (norm_boundaryPoint p.1)) (le_of_eq (norm_boundaryPoint p.2))
      hab (sub_pos.mpr hs1) hs (sub_add_cancel _ _)
    rw [hinter] at hlt
    have hz : (1 - t) • (boundaryPoint q.1 : ℂ) + t • boundaryPoint q.2 =
        boundaryPoint q.1 := by rw [← hcd]; module
    rw [hz, norm_boundaryPoint] at hlt
    exact lt_irrefl 1 hlt
  have hu : (boundaryPoint p.2 : ℂ) - boundaryPoint p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  obtain ⟨a, ha⟩ := parallel_of_det2_eq_zero hu hD
  let u : ℝ := s - t * a
  have hqc : (boundaryPoint q.1 : ℂ) = boundaryPoint p.1 +
      u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by
    calc
      (boundaryPoint q.1 : ℂ) =
          ((1 - t) • (boundaryPoint q.1 : ℂ) + t • boundaryPoint q.2) -
            t • ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by
              rw [combo_eq_add_smul]
              abel
      _ = ((1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2) -
            t • ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by rw [hinter]
      _ = boundaryPoint p.1 + s • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) -
            t • (a • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1)) := by
              rw [ha, combo_eq_add_smul]
      _ = boundaryPoint p.1 + u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by
        dsimp [u]
        push_cast
        ring
  have hqd : (boundaryPoint q.2 : ℂ) = boundaryPoint p.1 +
      (u + a) • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by
    calc
      (boundaryPoint q.2 : ℂ) = boundaryPoint q.1 +
          ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by abel
      _ = boundaryPoint p.1 + u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) +
          ((boundaryPoint q.2 : ℂ) - boundaryPoint q.1) := by rw [hqc]
      _ = boundaryPoint p.1 + u • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) +
          a • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by rw [ha]
      _ = boundaryPoint p.1 + (u + a) •
          ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) := by rw [add_smul]; abel
  rcases endpoint_on_line_of_norm_one (norm_boundaryPoint p.1) (norm_boundaryPoint p.2)
    (norm_boundaryPoint q.1) hqc with hc | hc
  · rcases endpoint_on_line_of_norm_one (norm_boundaryPoint p.1) (norm_boundaryPoint p.2)
      (norm_boundaryPoint q.2) hqd with hd | hd
    · exfalso
      apply hab
      have hz : s • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) = 0 := by
        calc
          s • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) =
              ((1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2) -
                boundaryPoint p.1 := by rw [combo_eq_add_smul]; abel
          _ = 0 := by rw [hinter, hc, hd]; module
      have hs0 : s ≠ 0 := ne_of_gt hs
      have hba : (boundaryPoint p.2 : ℂ) = boundaryPoint p.1 := by
        simpa [hs0, sub_eq_zero] using hz
      exact hba.symm
    · ext z
      change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ↔
        (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
      rw [hc, hd]
  · rcases endpoint_on_line_of_norm_one (norm_boundaryPoint p.1) (norm_boundaryPoint p.2)
      (norm_boundaryPoint q.2) hqd with hd | hd
    · ext z
      change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) ↔
        (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
      rw [hc, hd, segment_symm]
    · exfalso
      apply hab
      have hz : (1 - s) • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) = 0 := by
        calc
          (1 - s) • ((boundaryPoint p.2 : ℂ) - boundaryPoint p.1) =
              boundaryPoint p.2 -
                ((1 - s) • (boundaryPoint p.1 : ℂ) + s • boundaryPoint p.2) := by
                  rw [combo_eq_add_smul, sub_smul, one_smul]
                  abel
          _ = 0 := by rw [hinter, hc, hd]; module
      have hs0 : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs1)
      rcases smul_eq_zero.mp hz with hs0' | hba
      · exact (hs0 hs0').elim
      · exact (sub_eq_zero.mp hba).symm

private theorem eventually_not_nonCrossingPair
    {p q : ℕ → unitInterval × unitInterval} {p₀ q₀ : unitInterval × unitInterval}
    {s t : ℝ} (hp : Tendsto p atTop (𝓝 p₀)) (hq : Tendsto q atTop (𝓝 q₀))
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hinter : (1 - s) • (boundaryPoint p₀.1 : ℂ) + s • (boundaryPoint p₀.2 : ℂ) =
      (1 - t) • (boundaryPoint q₀.1 : ℂ) + t • (boundaryPoint q₀.2 : ℂ))
    (hD : circleD (p₀, q₀) ≠ 0) :
    ∀ᶠ n in atTop, ¬NonCrossingPair (p n) (q n) := by
  have hinter' : (boundaryPoint q₀.1 : ℂ) - (boundaryPoint p₀.1 : ℂ) =
      s • ((boundaryPoint p₀.2 : ℂ) - boundaryPoint p₀.1) -
        t • ((boundaryPoint q₀.2 : ℂ) - boundaryPoint q₀.1) := by
    calc
      (boundaryPoint q₀.1 : ℂ) - boundaryPoint p₀.1 =
          ((1 - t) • (boundaryPoint q₀.1 : ℂ) + t • boundaryPoint q₀.2) -
            boundaryPoint p₀.1 + t • ((boundaryPoint q₀.1 : ℂ) - boundaryPoint q₀.2) := by
              module
      _ = ((1 - s) • (boundaryPoint p₀.1 : ℂ) + s • boundaryPoint p₀.2) -
            boundaryPoint p₀.1 + t • ((boundaryPoint q₀.1 : ℂ) - boundaryPoint q₀.2) := by
              rw [hinter]
      _ = s • ((boundaryPoint p₀.2 : ℂ) - boundaryPoint p₀.1) -
            t • ((boundaryPoint q₀.2 : ℂ) - boundaryPoint q₀.1) := by module
  have hcross1 : det2 (boundaryPoint q₀.1 - boundaryPoint p₀.1)
      (boundaryPoint q₀.2 - boundaryPoint q₀.1) = s * circleD (p₀, q₀) := by
    rw [hinter']
    simp [det2, circleD]
    ring
  have hcross2 : det2 (boundaryPoint q₀.1 - boundaryPoint p₀.1)
      (boundaryPoint p₀.2 - boundaryPoint p₀.1) = t * circleD (p₀, q₀) := by
    rw [hinter']
    simp [det2, circleD]
    ring
  have hparam1 : circleParam1 (p₀, q₀) = s := by
    unfold circleParam1
    rw [hcross1, mul_div_cancel_right₀ _ hD]
  have hparam2 : circleParam2 (p₀, q₀) = t := by
    unfold circleParam2
    rw [hcross2, mul_div_cancel_right₀ _ hD]
  have hDcont : ContinuousAt circleD (p₀, q₀) := by
    unfold circleD det2
    fun_prop
  have hcont1 : ContinuousAt circleParam1 (p₀, q₀) := by
    apply ContinuousAt.div
    · unfold det2
      fun_prop
    · exact hDcont
    · exact hD
  have hcont2 : ContinuousAt circleParam2 (p₀, q₀) := by
    apply ContinuousAt.div
    · unfold det2
      fun_prop
    · exact hDcont
    · exact hD
  have hpq : Tendsto (fun n => (p n, q n)) atTop (𝓝 (p₀, q₀)) := hp.prodMk_nhds hq
  have hDevent : ∀ᶠ n in atTop, circleD (p n, q n) ≠ 0 :=
    hDcont.tendsto.comp hpq |>.eventually (eventually_ne_nhds hD)
  have hsevent : ∀ᶠ n in atTop, circleParam1 (p n, q n) ∈ Ioo (0 : ℝ) 1 := by
    have hlim := hcont1.tendsto.comp hpq
    rw [hparam1] at hlim
    exact hlim.eventually (Ioo_mem_nhds hs hs1)
  have htevent : ∀ᶠ n in atTop, circleParam2 (p n, q n) ∈ Ioo (0 : ℝ) 1 := by
    have hlim := hcont2.tendsto.comp hpq
    rw [hparam2] at hlim
    exact hlim.eventually (Ioo_mem_nhds ht ht1)
  filter_upwards [hDevent, hsevent, htevent] with n hDn hsn htn
  let u := circleParam1 (p n, q n)
  let v := circleParam2 (p n, q n)
  let z : ClosedDisk :=
    ⟨(1 - u) • (boundaryPoint (p n).1 : ℂ) + u • (boundaryPoint (p n).2 : ℂ),
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint (p n).1).property
        (boundaryPoint (p n).2).property
        (openSegment_subset_segment ℝ _ _ ⟨1 - u, u, sub_pos.mpr hsn.2, hsn.1,
          sub_add_cancel _ _, rfl⟩)⟩
  have hz1 : z ∈ openChord (p n).1 (p n).2 :=
    ⟨1 - u, u, sub_pos.mpr hsn.2, hsn.1, sub_add_cancel _ _, rfl⟩
  have hz2 : z ∈ openChord (q n).1 (q n).2 := by
    refine ⟨1 - v, v, sub_pos.mpr htn.2, htn.1, sub_add_cancel _ _, ?_⟩
    exact (circleParam_inter (p n, q n) hDn).symm
  intro hnc
  rcases hnc with heq | hd
  · apply hDn
    have hc : (boundaryPoint (q n).1 : ℂ) ∈
        segment ℝ (boundaryPoint (p n).1 : ℂ) (boundaryPoint (p n).2 : ℂ) := by
      have hmem : boundaryPoint (q n).1 ∈ chord (p n).1 (p n).2 := by
        rw [heq]
        exact left_mem_segment ℝ _ _
      exact hmem
    have hd' : (boundaryPoint (q n).2 : ℂ) ∈
        segment ℝ (boundaryPoint (p n).1 : ℂ) (boundaryPoint (p n).2 : ℂ) := by
      have hmem : boundaryPoint (q n).2 ∈ chord (p n).1 (p n).2 := by
        rw [heq]
        exact right_mem_segment ℝ _ _
      exact hmem
    rcases endpoint_mem_segment_of_norm_one (norm_boundaryPoint _) (norm_boundaryPoint _)
      (norm_boundaryPoint _) hc with hqc | hqc <;>
    rcases endpoint_mem_segment_of_norm_one (norm_boundaryPoint _) (norm_boundaryPoint _)
      (norm_boundaryPoint _) hd' with hqd | hqd <;>
      simp [circleD, hqc, hqd, det2] <;> ring
  · exact Set.disjoint_left.mp hd hz1 hz2


/-- Noncrossing chord pairs are closed under coordinatewise limits. -/
theorem NonCrossingPair.of_tendsto
    {p q : ℕ → unitInterval × unitInterval} {p₀ q₀ : unitInterval × unitInterval}
    (hp : Tendsto p atTop (𝓝 p₀)) (hq : Tendsto q atTop (𝓝 q₀))
    (h : ∀ n, NonCrossingPair (p n) (q n)) : NonCrossingPair p₀ q₀ := by
  by_cases heq : chord p₀.1 p₀.2 = chord q₀.1 q₀.2
  · exact Or.inl heq
  apply Or.inr
  by_contra hd
  obtain ⟨z, hzp, hzq⟩ := Set.not_disjoint_iff.mp hd
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint p₀.1 : ℂ)
    (boundaryPoint p₀.2 : ℂ) at hzp
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint q₀.1 : ℂ)
    (boundaryPoint q₀.2 : ℂ) at hzq
  rw [openSegment_eq_image] at hzp hzq
  obtain ⟨s, ⟨hs, hs1⟩, hzs⟩ := hzp
  obtain ⟨t, ⟨ht, ht1⟩, hzt⟩ := hzq
  have hD : circleD (p₀, q₀) ≠ 0 := by
    intro hzero
    apply heq
    exact chord_eq_of_intersection_det_zero p₀ q₀ hs hs1 ht ht1 (hzs.trans hzt.symm) hzero
  obtain ⟨n, hn⟩ := (eventually_not_nonCrossingPair hp hq hs hs1 ht ht1
    (hzs.trans hzt.symm) hD).exists
  exact hn (h n)

private theorem nonCrossingFamily_closure {E : Set (unitInterval × unitInterval)}
    (hE : NonCrossingFamily E) : NonCrossingFamily (closure E) := by
  intro p hp q hq
  obtain ⟨ps, hps, hp⟩ := mem_closure_iff_seq_limit.mp hp
  obtain ⟨qs, hqs, hq⟩ := mem_closure_iff_seq_limit.mp hq
  exact NonCrossingPair.of_tendsto hp hq fun n => hE (ps n) (hps n) (qs n) (hqs n)

private noncomputable def chordPoint (x : (unitInterval × unitInterval) × unitInterval) :
    ClosedDisk :=
  ⟨(1 - (x.2 : ℝ)) • (boundaryPoint x.1.1 : ℂ) + (x.2 : ℝ) •
      (boundaryPoint x.1.2 : ℂ),
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint x.1.1).property
      (boundaryPoint x.1.2).property ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2,
        x.2.2.1, sub_add_cancel _ _, rfl⟩⟩

private theorem continuous_chordPoint : Continuous chordPoint := by
  unfold chordPoint
  fun_prop

private noncomputable def compactCoded (E : NonemptyCompacts (unitInterval × unitInterval)) :
    NonemptyCompacts ClosedDisk :=
  (E ×ˢ (⊤ : NonemptyCompacts unitInterval)).map chordPoint continuous_chordPoint

private theorem continuous_compactCoded : Continuous compactCoded := by
  exact continuous_chordPoint.nonemptyCompacts_map.comp
    (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_const))

private theorem coe_compactCoded (E : NonemptyCompacts (unitInterval × unitInterval)) :
    (compactCoded E : Set ClosedDisk) = ⋃ p ∈ E, chord p.1 p.2 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp : x.1 ∈ (E : Set (unitInterval × unitInterval)) := hx.1
    apply Set.mem_iUnion.mpr
    refine ⟨x.1, Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩
    exact ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2, x.2.2.1,
      sub_add_cancel _ _, rfl⟩
  · intro hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨p, hz⟩ := hz
    obtain ⟨hp, hz⟩ := hz
    change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
    rw [segment_eq_image] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hz' : z = chordPoint (p, ⟨u, hu0, hu1⟩) := Subtype.ext hzu.symm
    subst z
    refine ⟨((p, ⟨u, hu0, hu1⟩) : (unitInterval × unitInterval) × unitInterval), ?_, ?_⟩
    · exact ⟨hp, Set.mem_univ _⟩
    · rfl

private noncomputable def compactOfFamily {E : Set (unitInterval × unitInterval)}
    (hE : E.Nonempty) : NonemptyCompacts (unitInterval × unitInterval) where
  carrier := closure E
  isCompact' := isClosed_closure.isCompact
  nonempty' := hE.closure

private theorem closure_chord_union_eq_compactCoded {E : Set (unitInterval × unitInterval)}
    (hE : E.Nonempty) :
    closure (⋃ p ∈ E, chord p.1 p.2) =
      (compactCoded (compactOfFamily hE) : Set ClosedDisk) := by
  apply subset_antisymm
  · apply closure_minimal _ (compactCoded (compactOfFamily hE)).isCompact.isClosed
    rw [coe_compactCoded]
    intro z hz
    obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨subset_closure hp, hz⟩⟩
  · rw [coe_compactCoded]
    apply iUnion₂_subset
    intro p hp z hz
    obtain ⟨ps, hps, hlim⟩ := mem_closure_iff_seq_limit.mp hp
    change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
    rw [segment_eq_image] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    let u' : unitInterval := ⟨u, hu0, hu1⟩
    have hz' : z = chordPoint (p, u') := Subtype.ext hzu.symm
    subst z
    have hlim' : Tendsto (fun n => chordPoint (ps n, u')) atTop
        (𝓝 (chordPoint (p, u'))) := continuous_chordPoint.continuousAt.tendsto.comp
      (hlim.prodMk_nhds tendsto_const_nhds)
    apply mem_closure_of_tendsto hlim'
    filter_upwards [] with n
    apply Set.mem_iUnion.mpr
    refine ⟨ps n, Set.mem_iUnion.mpr ⟨hps n, ?_⟩⟩
    exact ⟨1 - u', u', sub_nonneg.mpr u'.2.2, u'.2.1, sub_add_cancel _ _, rfl⟩

private theorem exists_seq_mem_of_tendsto
    {R : ℕ → NonemptyCompacts (unitInterval × unitInterval)}
    {R₀ : NonemptyCompacts (unitInterval × unitInterval)} (hR : Tendsto R atTop (𝓝 R₀))
    {p : unitInterval × unitInterval} (hp : p ∈ R₀) :
    ∃ ps : ℕ → unitInterval × unitInterval, (∀ n, ps n ∈ R n) ∧
      Tendsto ps atTop (𝓝 p) := by
  choose ps hps hd using fun n => (R n).isCompact.exists_infDist_eq_dist (R n).nonempty p
  refine ⟨ps, hps, ?_⟩
  have hin := (NonemptyCompacts.lipschitz_infDist_const p).continuous.tendsto R₀ |>.comp hR
  rw [Metric.infDist_zero_of_mem hp] at hin
  rw [tendsto_iff_dist_tendsto_zero]
  convert hin using 1
  ext n
  rw [dist_comm]
  exact (hd n).symm

private theorem nonCrossingFamily_of_nonemptyCompacts_tendsto
    {R : ℕ → NonemptyCompacts (unitInterval × unitInterval)}
    {R₀ : NonemptyCompacts (unitInterval × unitInterval)} (hR : Tendsto R atTop (𝓝 R₀))
    (h : ∀ n, NonCrossingFamily (R n : Set (unitInterval × unitInterval))) :
    NonCrossingFamily (R₀ : Set (unitInterval × unitInterval)) := by
  intro p hp q hq
  obtain ⟨ps, hps, hp'⟩ := exists_seq_mem_of_tendsto hR hp
  obtain ⟨qs, hqs, hq'⟩ := exists_seq_mem_of_tendsto hR hq
  exact NonCrossingPair.of_tendsto hp' hq' fun n => h n (ps n) (hps n) (qs n) (hqs n)

/-- Geodesic laminations form a closed subset of the Hausdorff space
`NonemptyCompacts ClosedDisk`. -/
theorem isClosed_isGeodesicLamination :
    IsClosed {K : NonemptyCompacts ClosedDisk | IsGeodesicLamination K} := by
  apply IsSeqClosed.isClosed
  intro L K hL hLK
  have hGL (n : ℕ) : IsGeodesicLamination (L n) := hL n
  choose E hEnc hEK using hGL
  have hEne (n : ℕ) : (E n).Nonempty := by
    by_contra hne
    have hraw := hEK n
    rw [Set.not_nonempty_iff_eq_empty.mp hne] at hraw
    have hempty : (L n : Set ClosedDisk) = ∅ := by simpa using hraw
    obtain ⟨x, hx⟩ := (L n).nonempty
    rw [hempty] at hx
    exact hx
  obtain ⟨R, φ, hφ, hR⟩ := SeqCompactSpace.tendsto_subseq
    (fun n => compactOfFamily (hEne n))
  have hRn (n : ℕ) : NonCrossingFamily (compactOfFamily (hEne n) : Set _) :=
    nonCrossingFamily_closure (hEnc n)
  have hRnc : NonCrossingFamily (R : Set (unitInterval × unitInterval)) :=
    nonCrossingFamily_of_nonemptyCompacts_tendsto hR fun n => hRn (φ n)
  have hEq (n : ℕ) : L n = compactCoded (compactOfFamily (hEne n)) :=
    NonemptyCompacts.ext ((hEK n).trans (closure_chord_union_eq_compactCoded (hEne n)))
  have hcode : Tendsto (fun n => compactCoded (compactOfFamily (hEne (φ n)))) atTop
      (𝓝 (compactCoded R)) := continuous_compactCoded.continuousAt.tendsto.comp hR
  have hcodeK : Tendsto (fun n => compactCoded (compactOfFamily (hEne (φ n)))) atTop
      (𝓝 K) := by
    have heq : (fun n => compactCoded (compactOfFamily (hEne (φ n)))) =
        (fun n => L (φ n)) := funext fun n => (hEq (φ n)).symm
    rw [heq]
    exact hLK.comp hφ.tendsto_atTop
  have hKR : K = compactCoded R := tendsto_nhds_unique hcodeK hcode
  rw [hKR]
  refine ⟨(R : Set (unitInterval × unitInterval)), hRnc, ?_⟩
  exact (compactCoded R).isCompact.isClosed.closure_eq.symm.trans
    (congrArg closure (coe_compactCoded R))

/-- The universe of geodesic laminations is compact in its induced Hausdorff topology. -/
noncomputable instance : CompactSpace Lamination :=
  isCompact_iff_compactSpace.mp isClosed_isGeodesicLamination.isCompact

/-- The union of a chord family, supplemented by the degenerate chord at time zero so that even the
empty relation has a nonempty coded set. -/
noncomputable def codedSet (E : Set (unitInterval × unitInterval)) : Set ClosedDisk :=
  chord 0 0 ∪ ⋃ p ∈ E, chord p.1 p.2

/-- The coded set of a closed chord relation is compact, including the degenerate zero chord. -/
theorem isCompact_codedSet_of_isClosed {R : Set (unitInterval × unitInterval)}
    (hR : IsClosed R) : IsCompact (codedSet R) := by
  let R' : NonemptyCompacts (unitInterval × unitInterval) :=
    { carrier := insert (0, 0) R,
      isCompact' := hR.isCompact.insert (0, 0),
      nonempty' := Set.insert_nonempty (0, 0) R }
  have hcompact := (compactCoded R').isCompact
  rw [coe_compactCoded] at hcompact
  change IsCompact (⋃ p ∈ insert (0, 0) R, chord p.1 p.2) at hcompact
  convert hcompact using 1
  ext z
  simp [codedSet]

/-- The total compact closure coded by any chord relation; nonemptiness uses only the degenerate
zero chord and no relation-regularity assumption. -/
noncomputable def codedCompactsOfRelation
    (E : Set (unitInterval × unitInterval)) : NonemptyCompacts ClosedDisk where
  carrier := closure (codedSet E)
  isCompact' := isClosed_closure.isCompact
  nonempty' := by
    apply Set.Nonempty.closure
    exact ⟨boundaryPoint 0, Or.inl (by simp [chord])⟩

/-- Noncrossing is symmetric in the two chord pairs. -/
theorem NonCrossingPair.symm {p q : unitInterval × unitInterval} :
    NonCrossingPair p q → NonCrossingPair q p := by
  rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr h.symm

private theorem nonCrossingPair_zero_left (p : unitInterval × unitInterval) :
    NonCrossingPair (0, 0) p := by
  by_cases h : chord 0 0 = chord p.1 p.2
  · exact Or.inl h
  apply Or.inr
  rw [Set.disjoint_left]
  intro z hz₀ hzp
  have hz₀' : z = boundaryPoint 0 := by
    apply Subtype.ext
    simpa [openChord] using hz₀
  apply h
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hzp
  have hne : (boundaryPoint p.1 : ℂ) = boundaryPoint p.2 := by
    by_contra hne
    rcases hzp with ⟨a, b, ha, hb, hab, hz⟩
    have hlt := norm_combo_lt_of_ne
      (show ‖(boundaryPoint p.1 : ℂ)‖ ≤ 1 by rw [norm_boundaryPoint])
      (show ‖(boundaryPoint p.2 : ℂ)‖ ≤ 1 by rw [norm_boundaryPoint])
      hne ha hb hab
    rw [hz, hz₀', norm_boundaryPoint] at hlt
    exact (lt_irrefl 1 hlt)
  rw [hne, openSegment_same] at hzp
  have hp : (boundaryPoint p.2 : ℂ) = boundaryPoint 0 := by
    rw [← hz₀']
    exact hzp.symm
  ext x
  change (x : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ) ↔
    (x : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
  rw [hne, hp]

/-- If the supplied chord relation is noncrossing, adding its zero-chord fallback and taking the
closure gives a geodesic lamination. Without that proved hypothesis this geometric conclusion is
not available. -/
theorem isGeodesicLamination_codedCompactsOfRelation
    {E : Set (unitInterval × unitInterval)} (hE : NonCrossingFamily E) :
    IsGeodesicLamination (codedCompactsOfRelation E) := by
  refine ⟨insert (0, 0) E, ?_, ?_⟩
  · intro p hp q hq
    rcases hp with (rfl | hp) <;> rcases hq with (rfl | hq)
    · exact Or.inl rfl
    · exact nonCrossingPair_zero_left q
    · exact NonCrossingPair.symm (nonCrossingPair_zero_left p)
    · exact hE p hp q hq
  · change closure (codedSet E) = closure _
    congr 1
    ext z
    simp [codedSet]

end BGW.Laminations
