/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic

/-!
# Geometric auxiliary lemmas for càdlàg coding

Oriented determinants separate the open chords associated with disjoint or nested time intervals.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations

noncomputable section

private def det2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private def det3 (a b c : unitInterval) : ℝ :=
  det2 (boundaryPoint b - boundaryPoint a) (boundaryPoint c - boundaryPoint a)

private theorem boundaryPoint_re (a : unitInterval) :
    (boundaryPoint a : ℂ).re = Real.cos (2 * Real.pi * (a : ℝ)) := by
  simp [boundaryPoint, Complex.exp_re]

private theorem boundaryPoint_im (a : unitInterval) :
    (boundaryPoint a : ℂ).im = -Real.sin (2 * Real.pi * (a : ℝ)) := by
  simp [boundaryPoint, Complex.exp_im]

private theorem det3_eq_sin (a b c : unitInterval) :
    det3 a b c = -(Real.sin (2 * Real.pi * ((c : ℝ) - b)) +
      Real.sin (2 * Real.pi * ((b : ℝ) - a)) -
      Real.sin (2 * Real.pi * ((c : ℝ) - a))) := by
  simp only [det3, det2, Complex.sub_re, Complex.sub_im, boundaryPoint_re, boundaryPoint_im]
  rw [show 2 * Real.pi * ((c : ℝ) - b) = 2 * Real.pi * c - 2 * Real.pi * b by ring,
    show 2 * Real.pi * ((b : ℝ) - a) = 2 * Real.pi * b - 2 * Real.pi * a by ring,
    show 2 * Real.pi * ((c : ℝ) - a) = 2 * Real.pi * c - 2 * Real.pi * a by ring,
    Real.sin_sub, Real.sin_sub, Real.sin_sub]
  ring


private theorem sin_sum_sub_identity (a b : ℝ) :
    Real.sin b + Real.sin a - Real.sin (a + b) =
      4 * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin ((a + b) / 2) := by
  have hcos : Real.cos ((b - a) / 2) - Real.cos ((a + b) / 2) =
      2 * Real.sin (a / 2) * Real.sin (b / 2) := by
    rw [Real.cos_sub_cos]
    rw [show ((b - a) / 2 + (a + b) / 2) / 2 = b / 2 by ring,
      show ((b - a) / 2 - (a + b) / 2) / 2 = -(a / 2) by ring, Real.sin_neg]
    ring
  rw [Real.sin_add_sin]
  rw [show Real.sin (a + b) =
      2 * Real.sin ((a + b) / 2) * Real.cos ((a + b) / 2) by
    calc
      Real.sin (a + b) = Real.sin (2 * ((a + b) / 2)) := by ring_nf
      _ = _ := Real.sin_two_mul _]
  rw [show b + a = a + b by ring]
  calc
    _ = 2 * Real.sin ((a + b) / 2) *
        (Real.cos ((b - a) / 2) - Real.cos ((a + b) / 2)) := by ring
    _ = _ := by rw [hcos]; ring

private theorem det3_eq (a b c : unitInterval) : det3 a b c =
    -4 * Real.sin (Real.pi * ((b : ℝ) - a)) * Real.sin (Real.pi * ((c : ℝ) - b)) *
      Real.sin (Real.pi * ((c : ℝ) - a)) := by
  rw [det3_eq_sin]
  rw [show 2 * Real.pi * ((c : ℝ) - a) = 2 * Real.pi * ((b : ℝ) - a) +
    2 * Real.pi * ((c : ℝ) - b) by ring, sin_sum_sub_identity]
  ring_nf

private theorem coe_sub_nonneg {a b : unitInterval} (h : a ≤ b) : 0 ≤ (b : ℝ) - a :=
  sub_nonneg.mpr (by exact_mod_cast h)

private theorem coe_sub_pos {a b : unitInterval} (h : a < b) : 0 < (b : ℝ) - a :=
  sub_pos.mpr (by exact_mod_cast h)

private theorem sin_unit_interval {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.sin (Real.pi * x) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx)
  exact (mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le).trans (mul_one Real.pi).le

private theorem sin_unit_interval_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < Real.sin (Real.pi * x) := by
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx)
  nlinarith [Real.pi_pos]

private theorem det3_nonpos (a b c : unitInterval) (hab : a ≤ b) (hbc : b ≤ c) :
    det3 a b c ≤ 0 := by
  rw [det3_eq]
  have h₁ := sin_unit_interval (coe_sub_nonneg hab)
    (by linarith [a.property.1, b.property.2] : (b : ℝ) - a ≤ 1)
  have h₂ := sin_unit_interval (coe_sub_nonneg hbc)
    (by linarith [b.property.1, c.property.2] : (c : ℝ) - b ≤ 1)
  have h₃ := sin_unit_interval (coe_sub_nonneg (hab.trans hbc))
    (by linarith [a.property.1, c.property.2] : (c : ℝ) - a ≤ 1)
  nlinarith [mul_nonneg (mul_nonneg h₁ h₂) h₃]

private theorem det3_neg (a b c : unitInterval) (hab : a < b) (hbc : b < c)
    (hac : (c : ℝ) - a < 1) : det3 a b c < 0 := by
  rw [det3_eq]
  have h₁ := sin_unit_interval_pos (coe_sub_pos hab)
    (by linarith [coe_sub_pos hbc] : (b : ℝ) - a < 1)
  have h₂ := sin_unit_interval_pos (coe_sub_pos hbc)
    (by linarith [coe_sub_pos hab, hac] : (c : ℝ) - b < 1)
  have h₃ := sin_unit_interval_pos (coe_sub_pos (hab.trans hbc)) hac
  nlinarith [mul_pos (mul_pos h₁ h₂) h₃]

private theorem det3_middle_nonneg (a b c : unitInterval) (hac : a ≤ c) (hcb : c ≤ b) :
    0 ≤ det3 a b c := by
  rw [det3_eq]
  have h₁ := sin_unit_interval (coe_sub_nonneg (hac.trans hcb))
    (by linarith [a.property.1, b.property.2] : (b : ℝ) - a ≤ 1)
  have h₂ := Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (sub_nonpos.mpr (by exact_mod_cast hcb)))
    (by nlinarith [Real.pi_pos, b.property.2, c.property.1] :
      -Real.pi ≤ Real.pi * ((c : ℝ) - b))
  have h₃ := sin_unit_interval (coe_sub_nonneg hac)
    (by linarith [a.property.1, c.property.2] : (c : ℝ) - a ≤ 1)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h₁ h₃) h₂]

private theorem det3_middle_pos (a b c : unitInterval) (hac : a < c) (hcb : c < b)
    (hab : (b : ℝ) - a < 1) : 0 < det3 a b c := by
  rw [det3_eq]
  have h₁ := sin_unit_interval_pos (coe_sub_pos (hac.trans hcb)) hab
  have h₂ := Real.sin_neg_of_neg_of_neg_pi_lt
    (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr (by exact_mod_cast hcb)))
    (by
      have hlow : -1 < (c : ℝ) - b := by linarith [coe_sub_pos hac, b.property.2, a.property.1]
      nlinarith [Real.pi_pos] :
      -Real.pi < Real.pi * ((c : ℝ) - b))
  have h₃ := sin_unit_interval_pos (coe_sub_pos hac)
    (lt_trans (by linarith [coe_sub_pos hcb] : (c : ℝ) - a < b - a) hab)
  nlinarith [mul_pos (mul_pos h₁ h₃) (neg_pos.mpr h₂)]

private theorem det2_smul (u v : ℂ) (a : ℝ) : det2 u (a • v) = a * det2 u v := by
  simp only [det2, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem det2_add (u v w : ℂ) : det2 u (v + w) = det2 u v + det2 u w := by
  simp only [det2, Complex.add_re, Complex.add_im]
  ring

private theorem det2_self (u : ℂ) : det2 u u = 0 := by
  simp only [det2]
  ring

private noncomputable def side (a b : unitInterval) (z : ℂ) : ℝ :=
  det2 (boundaryPoint b - boundaryPoint a) (z - boundaryPoint a)

private theorem side_eq_zero_of_mem_openSegment (a b : unitInterval) {z : ℂ}
    (hz : z ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ)) : side a b z = 0 := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  have heq : (u • (boundaryPoint a : ℂ) + v • boundaryPoint b) - boundaryPoint a =
      v • ((boundaryPoint b : ℂ) - boundaryPoint a) := by
    have huv' : u = 1 - v := by linarith
    rw [huv']
    module
  rw [side, heq, det2_smul, det2_self, mul_zero]

private theorem side_neg_of_mem_openSegment (a b c d : unitInterval) {z : ℂ}
    (hc : det3 a b c ≤ 0) (hd : det3 a b d ≤ 0) (hneg : det3 a b c < 0 ∨ det3 a b d < 0)
    (hz : z ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ)) : side a b z < 0 := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  have heq : (u • (boundaryPoint c : ℂ) + v • boundaryPoint d) - boundaryPoint a =
      u • ((boundaryPoint c : ℂ) - boundaryPoint a) +
        v • ((boundaryPoint d : ℂ) - boundaryPoint a) := by
    have huv' : u = 1 - v := by linarith
    rw [huv']
    module
  rw [side, heq, det2_add, det2_smul, det2_smul]
  change u * det3 a b c + v * det3 a b d < 0
  rcases hneg with hcneg | hdneg
  · have h₁ := mul_neg_of_pos_of_neg hu hcneg
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hv.le hd
    linarith
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos hu.le hc
    have h₂ := mul_neg_of_pos_of_neg hv hdneg
    linarith

private theorem side_pos_of_mem_openSegment (a b c d : unitInterval) {z : ℂ}
    (hc : 0 ≤ det3 a b c) (hd : 0 ≤ det3 a b d) (hpos : 0 < det3 a b c ∨ 0 < det3 a b d)
    (hz : z ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ)) : 0 < side a b z := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  have heq : (u • (boundaryPoint c : ℂ) + v • boundaryPoint d) - boundaryPoint a =
      u • ((boundaryPoint c : ℂ) - boundaryPoint a) +
        v • ((boundaryPoint d : ℂ) - boundaryPoint a) := by
    have huv' : u = 1 - v := by linarith
    rw [huv']
    module
  rw [side, heq, det2_add, det2_smul, det2_smul]
  change 0 < u * det3 a b c + v * det3 a b d
  rcases hpos with hcpos | hdpos
  · have h₁ := mul_pos hu hcpos
    have h₂ := mul_nonneg hv.le hd
    linarith
  · have h₁ := mul_nonneg hu.le hc
    have h₂ := mul_pos hv hdpos
    linarith

private theorem norm_boundaryPoint (t : unitInterval) : ‖(boundaryPoint t : ℂ)‖ = 1 := by
  rw [boundaryPoint, Complex.norm_exp]
  simp

private theorem eq_zero_one_of_boundaryPoint_eq {c d : unitInterval} (hcd : c < d)
    (h : (boundaryPoint c : ℂ) = boundaryPoint d) : c = 0 ∧ d = 1 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im] at hi
  have hnval : (d : ℝ) - c = n := by nlinarith [Real.pi_pos]
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := hnval ▸ coe_sub_pos hcd
    exact_mod_cast this
  have hnle : n ≤ 1 := by
    have : (n : ℝ) ≤ 1 := by rw [← hnval]; linarith [c.property.1, d.property.2]
    exact_mod_cast this
  have hn1 : n = 1 := by omega
  rw [hn1] at hnval
  norm_num at hnval
  constructor
  · apply Subtype.ext
    change (c : ℝ) = 0
    linarith [c.property.1, d.property.2]
  · apply Subtype.ext
    change (d : ℝ) = 1
    linarith [c.property.1, d.property.2]

private theorem nonCrossingPair_of_nested {a b c d : unitInterval}
    (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) :
    NonCrossingPair (a, b) (c, d) := by
  by_cases heq : a = c ∧ d = b
  · exact Or.inl (by rw [heq.1, heq.2])
  by_cases hp : a = 0 ∧ b = 1
  · apply Or.inr
    rw [Set.disjoint_left]
    intro z hzab hzcd
    change (z : ℂ) ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) at hzab
    rw [hp.1, hp.2, ← boundaryPoint_zero_eq_one, openSegment_same] at hzab
    have hz0 : (z : ℂ) = boundaryPoint 0 := hzab
    have hne : (boundaryPoint c : ℂ) ≠ boundaryPoint d := by
      intro h
      obtain ⟨hc0, hd1⟩ := eq_zero_one_of_boundaryPoint_eq hcd h
      exact heq ⟨hp.1.trans hc0.symm, hd1.trans hp.2.symm⟩
    change (z : ℂ) ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) at hzcd
    rcases hzcd with ⟨u, v, hu, hv, huv, hz⟩
    have hlt := norm_combo_lt_of_ne (norm_boundaryPoint c).le (norm_boundaryPoint d).le
      hne hu hv huv
    rw [hz, hz0, norm_boundaryPoint] at hlt
    exact (lt_irrefl 1 hlt)
  have habspan : (b : ℝ) - a < 1 := by
    rcases lt_or_eq_of_le (show (b : ℝ) - a ≤ 1 by linarith [a.property.1, b.property.2]) with h | h
    · exact h
    · exfalso
      apply hp
      constructor
      · apply Subtype.ext
        dsimp
        linarith [a.property.1, b.property.2]
      · apply Subtype.ext
        dsimp
        linarith [a.property.1, b.property.2]
  apply Or.inr
  rw [Set.disjoint_left]
  intro z hzab hzcd
  have hc : 0 ≤ det3 a b c := det3_middle_nonneg _ _ _ hac (hcd.le.trans hdb)
  have hd : 0 ≤ det3 a b d := det3_middle_nonneg _ _ _ (hac.trans hcd.le) hdb
  have hpos : 0 < det3 a b c ∨ 0 < det3 a b d := by
    by_cases hac' : a = c
    · right
      have hlt : d < b := lt_of_le_of_ne hdb (fun h => heq ⟨hac', h⟩)
      apply det3_middle_pos _ _ _ (show a < d from hac'.symm ▸ hcd) hlt habspan
    · left
      have haclt : a < c := lt_of_le_of_ne hac hac'
      exact det3_middle_pos a b c haclt (hcd.trans_le hdb) habspan
  exact (side_pos_of_mem_openSegment a b c d hc hd hpos hzcd).ne'
    (side_eq_zero_of_mem_openSegment a b hzab)

private theorem nonCrossingPair_of_disjoint_right {a b c d : unitInterval}
    (hab : a < b) (hcd : c < d) (hbc : b ≤ c) :
    NonCrossingPair (a, b) (c, d) := by
  by_cases hwrap : a = 0 ∧ b = c ∧ d = 1
  · apply Or.inl
    rw [hwrap.1, hwrap.2.1, hwrap.2.2]
    change chord 0 c = chord c 1
    unfold chord
    rw [← boundaryPoint_zero_eq_one, segment_symm]
  apply Or.inr
  rw [Set.disjoint_left]
  intro z hzab hzcd
  have hc : det3 a b c ≤ 0 := det3_nonpos _ _ _ hab.le hbc
  have hd : det3 a b d ≤ 0 := det3_nonpos _ _ _ hab.le (hbc.trans hcd.le)
  have hneg : det3 a b c < 0 ∨ det3 a b d < 0 := by
    by_cases h : b = c
    · right
      apply det3_neg _ _ _ hab (h ▸ hcd)
      rcases lt_or_eq_of_le (show (d : ℝ) - a ≤ 1 by
        linarith [a.property.1, d.property.2]) with hd' | hd'
      · exact hd'
      · exfalso
        apply hwrap
        refine ⟨?_, h, ?_⟩
        · apply Subtype.ext
          dsimp
          linarith [a.property.1, d.property.2]
        · apply Subtype.ext
          dsimp
          linarith [a.property.1, d.property.2]
    · left
      have hbc'' : b < c := lt_of_le_of_ne hbc h
      apply det3_neg _ _ _ hab hbc''
      exact_mod_cast (show (c : ℝ) - a < 1 by
        have hcd' : (c : ℝ) < d := by exact_mod_cast hcd
        linarith [a.property.1, d.property.2])
  exact (side_neg_of_mem_openSegment a b c d hc hd hneg hzcd).ne
    (side_eq_zero_of_mem_openSegment a b hzab)

/-- A degenerate chord does not cross any chord: either the chords agree, or their open
versions are disjoint. -/
theorem nonCrossingPair_diagonal_left (s : unitInterval) (q : unitInterval × unitInterval) :
    NonCrossingPair (s, s) q := by
  by_cases hq : (boundaryPoint q.1 : ℂ) = boundaryPoint q.2
  · by_cases hs : (boundaryPoint s : ℂ) = boundaryPoint q.1
    · apply Or.inl
      unfold chord
      rw [hs, hq]
    · apply Or.inr
      rw [Set.disjoint_left]
      intro z hzs hzq
      change (z : ℂ) ∈ openSegment ℝ (boundaryPoint s : ℂ) (boundaryPoint s : ℂ) at hzs
      change (z : ℂ) ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) at hzq
      rw [openSegment_same] at hzs
      rw [hq, openSegment_same] at hzq
      exact hs (hzs.symm.trans (hzq.trans hq.symm))
  · apply Or.inr
    rw [Set.disjoint_left]
    intro z hzs hzq
    change (z : ℂ) ∈ openSegment ℝ (boundaryPoint s : ℂ) (boundaryPoint s : ℂ) at hzs
    change (z : ℂ) ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) at hzq
    rw [openSegment_same] at hzs
    have hz0 : (z : ℂ) = boundaryPoint s := hzs
    rcases hzq with ⟨u, v, hu, hv, huv, hz⟩
    have hlt := norm_combo_lt_of_ne (norm_boundaryPoint q.1).le (norm_boundaryPoint q.2).le
      hq hu hv huv
    rw [hz, hz0, norm_boundaryPoint] at hlt
    exact (lt_irrefl 1 hlt)

/-- Ordered chord pairs whose intervals are disjoint or nested do not cross. Shared endpoints and
the boundary identification of times zero and one are included. -/
theorem nonCrossingPair_of_ordered {a b c d : unitInterval}
    (hab : a < b) (hcd : c < d)
    (h : b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d)) :
    NonCrossingPair (a, b) (c, d) := by
  rcases h with hbc | hda | ⟨hac, hdb⟩ | ⟨hca, hbd⟩
  · exact nonCrossingPair_of_disjoint_right hab hcd hbc
  · exact NonCrossingPair.symm (nonCrossingPair_of_disjoint_right hcd hab hda)
  · exact nonCrossingPair_of_nested hcd hac hdb
  · exact NonCrossingPair.symm (nonCrossingPair_of_nested hab hca hbd)

