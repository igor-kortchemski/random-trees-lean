/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic

/-!
# Crossing criterion for boundary chords

For boundary times `a < b` and `c < d` whose chords are nondegenerate, the open chords meet
outside a common chord exactly when the endpoints alternate. Both directions use the sign of an
oriented area, a product of three sines of time differences; the parallel case reduces to
equality of chords. The arguments adapt the private geometry of `BGW.Laminations.Basic`,
`BGW.Laminations.Finite` and `BGW.Laminations.Convergence`.
-/

@[expose] public section

open Set

namespace BGW.Laminations
namespace BrownianAux

/-- Boundary points lie on the unit circle. -/
theorem norm_boundaryPoint (t : unitInterval) : ‖(boundaryPoint t : ℂ)‖ = 1 := by
  rw [boundaryPoint, Complex.norm_exp]
  simp

/-- Oriented area of two plane vectors. -/
private def det2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Oriented area of the triangle with boundary vertices at times `a`, `b`, `x`. -/
private noncomputable def side (a b x : unitInterval) : ℝ :=
  det2 (boundaryPoint b - boundaryPoint a) (boundaryPoint x - boundaryPoint a)

/-- A unit vector on a segment between unit vectors is one of its endpoints. -/
theorem endpoint_mem_segment_of_norm_one {a b c : ℂ}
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

/-- Two chords meeting at interior parameters with parallel directions coincide. -/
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

/-- Cartesian coordinates of a boundary point. -/
theorem boundaryPoint_re_im (t : unitInterval) :
    (boundaryPoint t : ℂ).re = Real.cos (-2 * Real.pi * (t : ℝ)) ∧
      (boundaryPoint t : ℂ).im = Real.sin (-2 * Real.pi * (t : ℝ)) := by
  change (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ))).re = _ ∧
    (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ))).im = _
  have he : -2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ) =
      ((-2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private theorem side_eq_trig (a b x : unitInterval) :
    side a b x = 4 * Real.sin (Real.pi * ((b : ℝ) - a)) *
      Real.sin (Real.pi * ((x : ℝ) - a)) * Real.sin (Real.pi * ((b : ℝ) - x)) := by
  rw [side, det2]
  have ha := boundaryPoint_re_im a
  have hb := boundaryPoint_re_im b
  have hx := boundaryPoint_re_im x
  simp only [Complex.sub_re, Complex.sub_im, ha.1, ha.2, hb.1, hb.2, hx.1, hx.2]
  let A : ℝ := -2 * Real.pi * (a : ℝ)
  let B : ℝ := -2 * Real.pi * (b : ℝ)
  let X : ℝ := -2 * Real.pi * (x : ℝ)
  change (Real.cos B - Real.cos A) * (Real.sin X - Real.sin A) -
      (Real.sin B - Real.sin A) * (Real.cos X - Real.cos A) = _
  have hBA : Real.pi * ((b : ℝ) - a) = A / 2 - B / 2 := by
    dsimp [A, B]
    ring
  have hXA : Real.pi * ((x : ℝ) - a) = A / 2 - X / 2 := by
    dsimp [A, X]
    ring
  have hBX : Real.pi * ((b : ℝ) - x) = X / 2 - B / 2 := by
    dsimp [B, X]
    ring
  rw [hBA, hXA, hBX]
  have hsA : Real.sin A = 2 * Real.sin (A / 2) * Real.cos (A / 2) := by
    simpa only [show 2 * (A / 2) = A by ring] using Real.sin_two_mul (A / 2)
  have hsB : Real.sin B = 2 * Real.sin (B / 2) * Real.cos (B / 2) := by
    simpa only [show 2 * (B / 2) = B by ring] using Real.sin_two_mul (B / 2)
  have hsX : Real.sin X = 2 * Real.sin (X / 2) * Real.cos (X / 2) := by
    simpa only [show 2 * (X / 2) = X by ring] using Real.sin_two_mul (X / 2)
  have hcA : Real.cos A = 2 * Real.cos (A / 2) ^ 2 - 1 := by
    simpa only [show 2 * (A / 2) = A by ring] using Real.cos_two_mul (A / 2)
  have hcB : Real.cos B = 2 * Real.cos (B / 2) ^ 2 - 1 := by
    simpa only [show 2 * (B / 2) = B by ring] using Real.cos_two_mul (B / 2)
  have hcX : Real.cos X = 2 * Real.cos (X / 2) ^ 2 - 1 := by
    simpa only [show 2 * (X / 2) = X by ring] using Real.cos_two_mul (X / 2)
  simp only [Real.sin_sub]
  rw [hsA, hsB, hsX, hcA, hcB, hcX]
  ring_nf
  have hsA' : Real.cos (A / 2) ^ 2 = 1 - Real.sin (A / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (A / 2)]
  have hsB' : Real.cos (B / 2) ^ 2 = 1 - Real.sin (B / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (B / 2)]
  have hsX' : Real.cos (X / 2) ^ 2 = 1 - Real.sin (X / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (X / 2)]
  ring_nf at hsA' hsB' hsX'
  rw [hsA', hsB', hsX']
  ring

private theorem sin_pi_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])

private theorem sin_pi_neg {x : ℝ} (h0 : -1 < x) (h1 : x < 0) :
    Real.sin (Real.pi * x) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos h1)
    (by nlinarith [Real.pi_pos])

private theorem sin_pi_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Real.sin (Real.pi * x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos])

private theorem sin_pi_nonpos {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0) :
    Real.sin (Real.pi * x) ≤ 0 :=
  Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h1)
    (by nlinarith [Real.pi_pos])

/-- A boundary point strictly between the endpoints of a nondegenerate chord lies on its
positive side. -/
private theorem side_pos {a b x : unitInterval} (hax : a < x) (hxb : x < b)
    (hba : (b : ℝ) - a < 1) : 0 < side a b x := by
  have hax' : (a : ℝ) < x := hax
  have hxb' : (x : ℝ) < b := hxb
  rw [side_eq_trig]
  have h1 := sin_pi_pos (x := (b : ℝ) - a) (by linarith) hba
  have h2 := sin_pi_pos (x := (x : ℝ) - a) (by linarith) (by linarith)
  have h3 := sin_pi_pos (x := (b : ℝ) - x) (by linarith) (by linarith)
  exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3

/-- A boundary point after the chord, and distinct from its first endpoint on the circle, lies on
its negative side. -/
private theorem side_neg_right {a b x : unitInterval} (hab : a < b) (hbx : b < x)
    (hxa : (x : ℝ) - a < 1) : side a b x < 0 := by
  have hab' : (a : ℝ) < b := hab
  have hbx' : (b : ℝ) < x := hbx
  rw [side_eq_trig]
  have h1 := sin_pi_pos (x := (b : ℝ) - a) (by linarith) (by linarith)
  have h2 := sin_pi_pos (x := (x : ℝ) - a) (by linarith) hxa
  have h3 := sin_pi_neg (x := (b : ℝ) - x) (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) h1) h2) h3

/-- A boundary point before the chord, and distinct from its second endpoint on the circle, lies on
its negative side. -/
private theorem side_neg_left {a b x : unitInterval} (hxa : x < a) (hab : a < b)
    (hbx : (b : ℝ) - x < 1) : side a b x < 0 := by
  have hab' : (a : ℝ) < b := hab
  have hxa' : (x : ℝ) < a := hxa
  rw [side_eq_trig]
  have h1 := sin_pi_pos (x := (b : ℝ) - a) (by linarith) (by linarith)
  have h2 := sin_pi_neg (x := (x : ℝ) - a) (by linarith) (by linarith)
  have h3 := sin_pi_pos (x := (b : ℝ) - x) (by linarith) hbx
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h1) h2) h3

/-- Only boundary points strictly between the endpoints lie on the positive side. -/
private theorem mem_Ioo_of_side_pos {a b x : unitInterval} (hab : a < b)
    (hba : (b : ℝ) - a < 1) (h : 0 < side a b x) : a < x ∧ x < b := by
  have hab' : (a : ℝ) < b := hab
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  by_contra hx
  apply (not_lt_of_ge _) h
  rw [side_eq_trig]
  have h1 := sin_pi_pos (x := (b : ℝ) - a) (by linarith) hba
  rcases not_and_or.mp hx with hxa | hxb
  · have hxa' : (x : ℝ) ≤ a := le_of_not_gt hxa
    have h2 := sin_pi_nonpos (x := (x : ℝ) - a) (by linarith) (by linarith)
    have h3 := sin_pi_nonneg (x := (b : ℝ) - x) (by linarith) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) h1.le) h2) h3
  · have hxb' : (b : ℝ) ≤ x := le_of_not_gt hxb
    have h2 := sin_pi_nonneg (x := (x : ℝ) - a) (by linarith) (by linarith)
    have h3 := sin_pi_nonpos (x := (b : ℝ) - x) (by linarith) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) h1.le) h2) h3

private theorem intersection_side_formulas {a b c d : unitInterval} {s t : ℝ}
    (hinter : (1 - s) • (boundaryPoint a : ℂ) + s • (boundaryPoint b : ℂ) =
      (1 - t) • (boundaryPoint c : ℂ) + t • (boundaryPoint d : ℂ)) :
    (side a b c = -t * det2 (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c) ∧
      side a b d = (1 - t) * det2 (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c)) ∧
    (side c d a = s * det2 (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c) ∧
      side c d b = -(1 - s) * det2 (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c)) := by
  let u : ℂ := boundaryPoint b - boundaryPoint a
  let v : ℂ := boundaryPoint d - boundaryPoint c
  have hi : (boundaryPoint a : ℂ) + s • u = (boundaryPoint c : ℂ) + t • v := by
    simpa only [combo_eq_add_smul] using hinter
  have hc : (boundaryPoint c : ℂ) - boundaryPoint a = s • u - t • v := by
    calc
      (boundaryPoint c : ℂ) - boundaryPoint a =
          ((boundaryPoint c : ℂ) + t • v) - t • v - boundaryPoint a := by abel
      _ = ((boundaryPoint a : ℂ) + s • u) - t • v - boundaryPoint a := by rw [← hi]
      _ = s • u - t • v := by abel
  have hd : (boundaryPoint d : ℂ) - boundaryPoint a = s • u + (1 - t) • v := by
    calc
      (boundaryPoint d : ℂ) - boundaryPoint a =
          ((boundaryPoint c : ℂ) - boundaryPoint a) + v := by dsimp [v]; abel
      _ = (s • u - t • v) + v := by rw [hc]
      _ = s • u + (1 - t) • v := by module
  have ha : (boundaryPoint a : ℂ) - boundaryPoint c = -s • u + t • v := by
    calc
      (boundaryPoint a : ℂ) - boundaryPoint c =
          -((boundaryPoint c : ℂ) - boundaryPoint a) := by abel
      _ = -s • u + t • v := by rw [hc]; module
  have hb : (boundaryPoint b : ℂ) - boundaryPoint c = (1 - s) • u + t • v := by
    calc
      (boundaryPoint b : ℂ) - boundaryPoint c =
          ((boundaryPoint b : ℂ) - boundaryPoint a) -
            ((boundaryPoint c : ℂ) - boundaryPoint a) := by abel
      _ = (1 - s) • u + t • v := by rw [hc]; module
  simp [side, det2, u, v, hc, hd, ha, hb]
  constructor <;> constructor <;> ring

/-- If two nondegenerate chords share an interior point, then they coincide or their endpoints
alternate. -/
theorem chord_eq_or_alternating_of_mem_openChord {a b c d : unitInterval}
    (hab : a < b) (hba : (b : ℝ) - a < 1) (hcd : c < d) (hdc : (d : ℝ) - c < 1)
    {z : ClosedDisk} (hz₁ : z ∈ openChord a b) (hz₂ : z ∈ openChord c d) :
    chord a b = chord c d ∨ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) at hz₁
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) at hz₂
  rw [openSegment_eq_image] at hz₁ hz₂
  obtain ⟨s, ⟨hs, hs1⟩, hzs⟩ := hz₁
  obtain ⟨t, ⟨ht, ht1⟩, hzt⟩ := hz₂
  have hinter := hzs.trans hzt.symm
  by_cases hD : det2 (boundaryPoint b - boundaryPoint a)
      (boundaryPoint d - boundaryPoint c) = 0
  · exact Or.inl (chord_eq_of_intersection_det_zero (a, b) (c, d) hs hs1 ht ht1 hinter hD)
  right
  obtain ⟨⟨hsc, hsd⟩, ⟨hsa, hsb⟩⟩ := intersection_side_formulas hinter
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hc := mem_Ioo_of_side_pos hab hba (by rw [hsc]; nlinarith)
    have hb := mem_Ioo_of_side_pos hcd hdc (by rw [hsb]; nlinarith)
    exact Or.inl ⟨hc.1, hc.2, hb.2⟩
  · have hd := mem_Ioo_of_side_pos hab hba (by rw [hsd]; nlinarith)
    have ha := mem_Ioo_of_side_pos hcd hdc (by rw [hsa]; nlinarith)
    exact Or.inr ⟨ha.1, ha.2, hd.2⟩

/-- Chords with strictly alternating endpoints cross: they are distinct and their open chords
meet. The last hypothesis excludes the identification of times `0` and `1`. -/
theorem not_nonCrossingPair_of_alternating {a b c d : unitInterval}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hda : (d : ℝ) - a < 1) :
    ¬ NonCrossingPair (a, b) (c, d) := by
  have hac' : (a : ℝ) < c := hac
  have hcb' : (c : ℝ) < b := hcb
  have hbd' : (b : ℝ) < d := hbd
  have h₁ : 0 < side a b c := side_pos hac hcb (by linarith)
  have h₂ : side a b d < 0 := side_neg_right (hac.trans hcb) hbd hda
  have h₃ : 0 < side c d b := side_pos hcb hbd (by linarith)
  have h₄ : side c d a < 0 := side_neg_left hac (hcb.trans hbd) (by linarith)
  let A : ℂ := boundaryPoint a
  let B : ℂ := boundaryPoint b
  let C : ℂ := boundaryPoint c
  let D : ℂ := boundaryPoint d
  let Δ : ℝ := det2 (B - A) (D - C)
  let X : ℝ := det2 (C - A) (B - A)
  let Y : ℝ := det2 (C - A) (D - C)
  have e₁ : side a b c = -X := by
    simp only [side, det2, X, A, B, C, Complex.sub_re, Complex.sub_im]
    ring
  have e₂ : side a b d = -X + Δ := by
    simp only [side, det2, X, Δ, A, B, C, D, Complex.sub_re, Complex.sub_im]
    ring
  have e₃ : side c d b = -Δ + Y := by
    simp only [side, det2, Y, Δ, A, B, C, D, Complex.sub_re, Complex.sub_im]
    ring
  have e₄ : side c d a = Y := by
    simp only [side, det2, Y, A, C, D, Complex.sub_re, Complex.sub_im]
    ring
  have hΔ : Δ < 0 := by linarith
  have hΔ0 : Δ ≠ 0 := hΔ.ne
  let s : ℝ := Y / Δ
  let t : ℝ := X / Δ
  have hs : 0 < s := div_pos_of_neg_of_neg (by linarith) hΔ
  have hs1 : s < 1 := (div_lt_one_of_neg hΔ).mpr (by linarith)
  have ht : 0 < t := div_pos_of_neg_of_neg (by linarith) hΔ
  have ht1 : t < 1 := (div_lt_one_of_neg hΔ).mpr (by linarith)
  have hsΔ : s * Δ = Y := div_mul_cancel₀ _ hΔ0
  have htΔ : t * Δ = X := div_mul_cancel₀ _ hΔ0
  have hinter : (1 - s) • A + s • B = (1 - t) • C + t • D := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      apply mul_left_cancel₀ hΔ0
      simp only [Δ, X, Y, det2, Complex.sub_re, Complex.sub_im] at hsΔ htΔ ⊢
      linear_combination (B.re - A.re) * hsΔ - (D.re - C.re) * htΔ
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      apply mul_left_cancel₀ hΔ0
      simp only [Δ, X, Y, det2, Complex.sub_re, Complex.sub_im] at hsΔ htΔ ⊢
      linear_combination (B.im - A.im) * hsΔ - (D.im - C.im) * htΔ
  rintro (heq | hdisj)
  · have hmem : boundaryPoint c ∈ chord a b := by
      rw [heq]
      exact left_mem_segment ℝ _ _
    rcases endpoint_mem_segment_of_norm_one (norm_boundaryPoint a) (norm_boundaryPoint b)
      (norm_boundaryPoint c) hmem with hca | hcb''
    · have h0 : side a b c = 0 := by
        simp only [side, det2]
        rw [hca]
        simp
      linarith
    · have h0 : side a b c = 0 := by
        simp only [side, det2]
        rw [hcb'']
        ring
      linarith
  · let z : ClosedDisk := ⟨(1 - s) • A + s • B,
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint a).property
        (boundaryPoint b).property ⟨1 - s, s, sub_nonneg.mpr hs1.le, hs.le,
          sub_add_cancel _ _, rfl⟩⟩
    have hz₁ : z ∈ openChord a b := ⟨1 - s, s, sub_pos.mpr hs1, hs, sub_add_cancel _ _, rfl⟩
    have hz₂ : z ∈ openChord c d :=
      ⟨1 - t, t, sub_pos.mpr ht1, ht, sub_add_cancel _ _, hinter.symm⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂

/-- A chord with equal boundary endpoints is compatible with every chord. -/
theorem nonCrossingPair_of_boundaryPoint_eq {a b : unitInterval}
    (hab : boundaryPoint a = boundaryPoint b) (q : unitInterval × unitInterval) :
    NonCrossingPair (a, b) q := by
  by_cases h : chord a b = chord q.1 q.2
  · exact Or.inl h
  apply Or.inr
  rw [Set.disjoint_left]
  intro z hza hzq
  apply h
  have hz : z = boundaryPoint a := by
    apply Subtype.ext
    change (z : ℂ) ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) at hza
    rw [← hab, openSegment_same] at hza
    exact hza
  have hne : (boundaryPoint q.1 : ℂ) = boundaryPoint q.2 := by
    by_contra hne
    change (z : ℂ) ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) at hzq
    rcases hzq with ⟨u, v, hu, hv, huv, heq⟩
    have hlt := norm_combo_lt_of_ne (norm_boundaryPoint q.1).le (norm_boundaryPoint q.2).le
      hne hu hv huv
    rw [heq, hz, norm_boundaryPoint] at hlt
    exact lt_irrefl 1 hlt
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) at hzq
  rw [hne, openSegment_same] at hzq
  have hqa : (boundaryPoint q.2 : ℂ) = boundaryPoint a := by rw [← hz]; exact hzq.symm
  ext x
  change (x : ℂ) ∈ segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) ↔
    (x : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
  rw [← hab, hne, hqa]

/-- Compatibility of chord pairs is symmetric. -/
theorem nonCrossingPair_comm {p q : unitInterval × unitInterval} :
    NonCrossingPair p q → NonCrossingPair q p := by
  rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- A chord does not depend on the order of its endpoints. -/
theorem chord_comm (a b : unitInterval) : chord a b = chord b a := by
  ext z
  change _ ∈ segment ℝ _ _ ↔ _ ∈ segment ℝ _ _
  rw [segment_symm]

/-- Compatibility does not depend on the order of the endpoints of the first chord. -/
theorem nonCrossingPair_swap_left {a b : unitInterval} {q : unitInterval × unitInterval} :
    NonCrossingPair (b, a) q → NonCrossingPair (a, b) q := by
  rintro (h | h)
  · exact Or.inl ((chord_comm a b).trans h)
  · apply Or.inr
    rw [Set.disjoint_left] at h ⊢
    intro z hza hzq
    exact h (by
      change (z : ℂ) ∈ openSegment ℝ (boundaryPoint b : ℂ) (boundaryPoint a : ℂ)
      rw [openSegment_symm]
      exact hza) hzq

/-- Compatibility does not depend on the order of the endpoints of the second chord. -/
theorem nonCrossingPair_swap_right {p : unitInterval × unitInterval} {c d : unitInterval} :
    NonCrossingPair p (d, c) → NonCrossingPair p (c, d) := fun h =>
  nonCrossingPair_comm (nonCrossingPair_swap_left (nonCrossingPair_comm h))

/-- The times `0` and `1` give the same boundary point. -/
theorem boundaryPoint_eq_of_sub_eq_one {a b : unitInterval} (h : (b : ℝ) - a = 1) :
    boundaryPoint a = boundaryPoint b := by
  have ha : a = 0 := by
    apply Subtype.ext
    have := b.2.2
    have := a.2.1
    change (a : ℝ) = 0
    linarith
  have hb : b = 1 := by
    apply Subtype.ext
    have := b.2.2
    have := a.2.1
    change (b : ℝ) = 1
    linarith
  rw [ha, hb]
  exact boundaryPoint_zero_eq_one

end BrownianAux
end BGW.Laminations
