/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic
public import BGW.Combinatorics.NonCrossing.Basic

/-!
# Finite realizations of noncrossing partitions

Each block of a finite noncrossing partition contributes the closed chords between cyclically
consecutive vertices, including the wrapped edge from its maximum to its minimum. Their union is a
compact geodesic lamination. At zero labels, the total coding's degenerate zero chord supplies the
singleton fallback.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations

/-- Within a finite block, choose the least element strictly after `i`; at the block maximum wrap
to its minimum. For an empty block use `i`, although partition-generated blocks are nonempty. -/
noncomputable def cyclicSuccessor {n : ℕ} (B : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (B.filter fun j => i < j).Nonempty then
    (B.filter fun j => i < j).min' h
  else if hB : B.Nonempty then B.min' hB else i

/-- The cyclic successor always lies in a nonempty block. -/
theorem cyclicSuccessor_mem {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty) (i : Fin n) :
    cyclicSuccessor B i ∈ B := by
  by_cases h : (B.filter fun j => i < j).Nonempty
  · simp only [cyclicSuccessor, h, dite_true]
    exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ h)
  · simp only [cyclicSuccessor, h, hB, dite_false, dite_true]
    exact Finset.min'_mem _ hB

/-- Before a nonmaximal block element, the successor is the least greater block element and does
not wrap. -/
theorem cyclicSuccessor_of_exists_gt {n : ℕ} {B : Finset (Fin n)} {i : Fin n}
    (h : (B.filter fun j => i < j).Nonempty) :
    cyclicSuccessor B i = (B.filter fun j => i < j).min' h := by
  simp [cyclicSuccessor, h]

/-- At a block element with no greater block element, the cyclic successor is the block minimum.
This includes singleton blocks. -/
theorem cyclicSuccessor_of_not_exists_gt {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty)
    {i : Fin n} (h : ¬(B.filter fun j => i < j).Nonempty) :
    cyclicSuccessor B i = B.min' hB := by
  simp [cyclicSuccessor, h, hB]

/-- Paper label `i + 1` is at time `(i+1)/n`, hence at angle `-2π(i+1)/n`. -/
noncomputable def labelTime {n : ℕ} (i : Fin n) : unitInterval :=
  ⟨((i.1 + 1 : ℕ) : ℝ) / (n : ℝ), by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    constructor
    · exact div_nonneg (by positivity) hn.le
    · exact (div_le_one hn).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩

/-- Consecutive-element chords of all blocks, including wrapped last-to-first chords. Each pair in
the range records an element and its cyclic successor within that element's partition block. -/
noncomputable def finiteChordRelation {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) :
    Set (unitInterval × unitInterval) :=
  Set.range (fun i : Fin n =>
    (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i)))

/-- The raw set underlying `finiteCompacts` is the closure of the finite union of consecutive-block
chords; the extra zero chord is included by `codedSet`. -/
noncomputable def finiteCompacts {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (finiteChordRelation P)

/-- The exact raw-set identity: the finite realization is precisely the coded finite union of all
chords in `finiteChordRelation P`; closure adds no points because the relation is finite and each
chord is compact. The totalization fallback remains visible in `codedSet`. -/
theorem coe_finiteCompacts {n : ℕ} (P : BGW.Combinatorics.NonCrossingPartition n) :
    (finiteCompacts P : Set ClosedDisk) = codedSet (finiteChordRelation P) := by
  change closure (codedSet (finiteChordRelation P)) = codedSet (finiteChordRelation P)
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  exact (Set.finite_range _).isCompact_biUnion fun p _ => isCompact_chord p.1 p.2

/-- For a nonempty finite label set, the time-zero singleton is already in the finite block-chord
union, so the totalization fallback adds no point: the zero chord is redundant only for `n > 0`.
-/
theorem codedSet_finiteChordRelation_of_pos {n : ℕ} (hn : 0 < n)
    (P : BGW.Combinatorics.NonCrossingPartition n) :
    codedSet (finiteChordRelation P) = ⋃ p ∈ finiteChordRelation P, chord p.1 p.2 := by
  apply union_eq_right.mpr
  let i : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hi : labelTime i = 1 := by
    apply Subtype.ext
    change ((n - 1 + 1 : ℕ) : ℝ) / (n : ℝ) = 1
    rw [Nat.sub_add_cancel hn]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt hn))
  intro z hz
  have hz' : z = boundaryPoint 0 := by
    apply Subtype.ext
    simpa [chord] using hz
  subst z
  apply Set.mem_iUnion.mpr
  refine ⟨(labelTime i, labelTime (cyclicSuccessor (P.1.part i) i)), ?_⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨i, rfl⟩, ?_⟩
  change (boundaryPoint 0 : ℂ) ∈ segment ℝ _ _
  have hpoint : boundaryPoint 0 = boundaryPoint (labelTime i) := by
    rw [hi, boundaryPoint_zero_eq_one]
  rw [hpoint]
  exact left_mem_segment ℝ _ _

/-- With no labels, the finite chord relation is empty and the fallback gives precisely the
singleton at time zero; removing it would give the empty set, which is not in the chosen carrier. -/
theorem finiteCompacts_zero (P : BGW.Combinatorics.NonCrossingPartition 0) :
    (finiteCompacts P : Set ClosedDisk) = {boundaryPoint 0} := by
  rw [coe_finiteCompacts]
  ext z
  simp [codedSet, finiteChordRelation, chord, Set.mem_ofPred_eq]
  exact Subtype.coe_injective.eq_iff


private def detC (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private noncomputable def sideC (a b x : unitInterval) : ℝ :=
  detC (boundaryPoint b - boundaryPoint a) (boundaryPoint x - boundaryPoint a)

private theorem boundaryPoint_re_im (t : unitInterval) :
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

private theorem sideC_eq_trig (a b x : unitInterval) :
    sideC a b x = 4 * Real.sin (Real.pi * ((b : ℝ) - a)) *
      Real.sin (Real.pi * ((x : ℝ) - a)) * Real.sin (Real.pi * ((b : ℝ) - x)) := by
  rw [sideC, detC]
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


private theorem sin_pos_of_between {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])

private theorem sin_neg_of_between {x : ℝ} (h0 : -1 < x) (h1 : x < 0) :
    Real.sin (Real.pi * x) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos h1)
    (by nlinarith [Real.pi_pos])

private theorem sin_eq_zero_of_between {x : ℝ} (h0 : -1 < x) (h1 : x < 1)
    (hz : Real.sin (Real.pi * x) = 0) : x = 0 := by
  have hz' := (Real.sin_eq_zero_iff_of_lt_of_lt (x := Real.pi * x)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).mp hz
  exact (mul_eq_zero.mp hz').resolve_left Real.pi_ne_zero

private theorem sideC_pos_iff {a b x : unitInterval}
    (ha : 0 < (a : ℝ)) (hb : (b : ℝ) ≤ 1) (hx : 0 < (x : ℝ)) (hx1 : (x : ℝ) ≤ 1)
    (hab : a < b) : 0 < sideC a b x ↔ a < x ∧ x < b := by
  have habR : (a : ℝ) < b := hab
  have hba0 : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr habR
  have hba1 : (b : ℝ) - (a : ℝ) < 1 := by linarith
  have hsA : 0 < Real.sin (Real.pi * ((b : ℝ) - a)) := sin_pos_of_between hba0 hba1
  by_cases hxa : x ≤ a
  · have hxaR : (x : ℝ) ≤ a := hxa
    have hsB : Real.sin (Real.pi * ((x : ℝ) - a)) ≤ 0 := by
      rcases hxa.eq_or_lt with h | h
      · simp [← h]
      · have hR : (x : ℝ) < a := h
        exact (sin_neg_of_between (by linarith) (by linarith)).le
    have hsC : 0 < Real.sin (Real.pi * ((b : ℝ) - x)) :=
      sin_pos_of_between (by linarith) (by linarith)
    have hprod : 4 * Real.sin (Real.pi * ((b : ℝ) - a)) *
        Real.sin (Real.pi * ((x : ℝ) - a)) *
          Real.sin (Real.pi * ((b : ℝ) - x)) ≤ 0 := by
      have hBC := mul_nonpos_of_nonpos_of_nonneg hsB hsC.le
      have hout := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hsA.le) hBC
      nlinarith
    rw [sideC_eq_trig]
    constructor
    · intro hpos
      exact (not_lt_of_ge hprod hpos).elim
    · intro h
      exact (not_lt_of_ge hxa h.1).elim
  · have hax : a < x := lt_of_not_ge hxa
    by_cases hxb : b ≤ x
    · have hxbR : (b : ℝ) ≤ x := hxb
      have hsB : 0 < Real.sin (Real.pi * ((x : ℝ) - a)) :=
        sin_pos_of_between (by linarith) (by linarith)
      have hsC : Real.sin (Real.pi * ((b : ℝ) - x)) ≤ 0 := by
        rcases hxb.eq_or_lt with h | h
        · simp [← h]
        · have hR : (b : ℝ) < x := h
          exact (sin_neg_of_between (by linarith) (by linarith)).le
      have hprod : 4 * Real.sin (Real.pi * ((b : ℝ) - a)) *
          Real.sin (Real.pi * ((x : ℝ) - a)) *
            Real.sin (Real.pi * ((b : ℝ) - x)) ≤ 0 := by
        have hBC := mul_nonpos_of_nonneg_of_nonpos hsB.le hsC
        have hout := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hsA.le) hBC
        nlinarith
      rw [sideC_eq_trig]
      constructor
      · intro hpos
        exact (not_lt_of_ge hprod hpos).elim
      · intro h
        exact (not_lt_of_ge hxb h.2).elim
    · have hxb' : x < b := lt_of_not_ge hxb
      have haxR : (a : ℝ) < x := hax
      have hxbR' : (x : ℝ) < b := hxb'
      have hsB : 0 < Real.sin (Real.pi * ((x : ℝ) - a)) :=
        sin_pos_of_between (by linarith) (by linarith)
      have hsC : 0 < Real.sin (Real.pi * ((b : ℝ) - x)) :=
        sin_pos_of_between (by linarith) (by linarith)
      have hpos : 0 < 4 * Real.sin (Real.pi * ((b : ℝ) - a)) *
          Real.sin (Real.pi * ((x : ℝ) - a)) *
          Real.sin (Real.pi * ((b : ℝ) - x)) := by positivity
      rw [sideC_eq_trig]
      exact ⟨fun _ => ⟨hax, hxb'⟩, fun _ => hpos⟩

private theorem sideC_eq_zero_iff {a b x : unitInterval}
    (ha : 0 < (a : ℝ)) (hb : (b : ℝ) ≤ 1) (hx : 0 < (x : ℝ)) (hx1 : (x : ℝ) ≤ 1)
    (hab : a < b) :
    sideC a b x = 0 ↔ a = b ∨ x = a ∨ x = b := by
  have ha0 : 0 ≤ (a : ℝ) := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  have hb0 : 0 ≤ (b : ℝ) := b.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1' : (x : ℝ) ≤ 1 := x.2.2
  have habR : (a : ℝ) < b := hab
  rw [sideC_eq_trig]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | hz
    · rcases mul_eq_zero.mp h with h | hz
      · rcases mul_eq_zero.mp h with h | hAB
        · norm_num at h
        · left
          apply Subtype.ext
          have hz := sin_eq_zero_of_between (x := (b : ℝ) - a)
            (by linarith [b.2.1, a.2.2])
            (by linarith) hAB
          linarith
      · right
        left
        apply Subtype.ext
        have hz' := sin_eq_zero_of_between (x := (x : ℝ) - a)
          (by linarith)
          (by linarith) hz
        linarith
    · right
      right
      apply Subtype.ext
      have hz' := sin_eq_zero_of_between (x := (b : ℝ) - x)
        (by linarith [b.2.1, x.2.2])
        (by linarith) hz
      linarith
  · rintro (rfl | rfl | rfl) <;> simp

private theorem comboC (x y : ℂ) (r : ℝ) :
    (1 - r) • x + r • y = x + r • (y - x) := by module

private theorem intersection_side_formulas {a b c d : unitInterval} {s t : ℝ}
    (hinter : (1 - s) • (boundaryPoint a : ℂ) + s • (boundaryPoint b : ℂ) =
      (1 - t) • (boundaryPoint c : ℂ) + t • (boundaryPoint d : ℂ)) :
    (sideC a b c = -t * detC (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c) ∧
      sideC a b d = (1 - t) * detC (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c)) ∧
    (sideC c d a = s * detC (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c) ∧
      sideC c d b = -(1 - s) * detC (boundaryPoint b - boundaryPoint a)
        (boundaryPoint d - boundaryPoint c)) := by
  let u : ℂ := boundaryPoint b - boundaryPoint a
  let v : ℂ := boundaryPoint d - boundaryPoint c
  have hi : (boundaryPoint a : ℂ) + s • u = (boundaryPoint c : ℂ) + t • v := by
    simpa only [comboC] using hinter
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
  simp [sideC, detC, u, v, hc, hd, ha, hb]
  constructor <;> constructor <;> ring


private theorem chord_eq_or_alternating {a b c d : unitInterval}
    (ha : 0 < (a : ℝ)) (hb : (b : ℝ) ≤ 1) (hc : 0 < (c : ℝ)) (hd : (d : ℝ) ≤ 1)
    (hab : a < b) (hcd : c < d) {s t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (ht1 : t < 1)
    (hinter : (1 - s) • (boundaryPoint a : ℂ) + s • (boundaryPoint b : ℂ) =
      (1 - t) • (boundaryPoint c : ℂ) + t • (boundaryPoint d : ℂ)) :
    chord a b = chord c d ∨
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  have hb0 : 0 < (b : ℝ) := ha.trans hab
  have hc1 : (c : ℝ) ≤ 1 := c.2.2
  have hd0 : 0 < (d : ℝ) := hc.trans hcd
  by_cases hneAB : (boundaryPoint a : ℂ) = boundaryPoint b
  · left
    have hcd' : (boundaryPoint c : ℂ) = boundaryPoint d := by
      by_contra hne
      have hlt := norm_combo_lt_of_ne
        (le_of_eq (by
          change ‖(boundaryPoint c : ℂ)‖ = 1
          simp [boundaryPoint, Complex.norm_exp]))
        (le_of_eq (by
          change ‖(boundaryPoint d : ℂ)‖ = 1
          simp [boundaryPoint, Complex.norm_exp]))
        hne (sub_pos.mpr ht1) ht (sub_add_cancel _ _)
      rw [← hinter] at hlt
      have hz : (1 - s) • (boundaryPoint a : ℂ) + s • boundaryPoint b =
          boundaryPoint a := by rw [← hneAB]; module
      rw [hz] at hlt
      have hnorm : ‖(boundaryPoint a : ℂ)‖ = 1 := by
        simp [boundaryPoint, Complex.norm_exp]
      rw [hnorm] at hlt
      exact lt_irrefl 1 hlt
    have hac : (boundaryPoint a : ℂ) = boundaryPoint c := by
      calc
        (boundaryPoint a : ℂ) =
            (1 - s) • (boundaryPoint a : ℂ) + s • boundaryPoint b := by
              rw [← hneAB]
              module
        _ = (1 - t) • (boundaryPoint c : ℂ) + t • boundaryPoint d := hinter
        _ = boundaryPoint c := by rw [← hcd']; module
    have hbd : (boundaryPoint b : ℂ) = boundaryPoint d :=
      hneAB.symm.trans (hac.trans hcd')
    ext z
    simp [chord, hneAB, hcd', hbd]
  have hu : (boundaryPoint b : ℂ) - boundaryPoint a ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hneAB)
  obtain ⟨⟨hsc, hsd⟩, ⟨hsa, hsb⟩⟩ := intersection_side_formulas hinter
  let D := detC (boundaryPoint b - boundaryPoint a) (boundaryPoint d - boundaryPoint c)
  by_cases hD : D = 0
  · change sideC a b c = -t * D at hsc
    change sideC a b d = (1 - t) * D at hsd
    have hsc0 : sideC a b c = 0 := by rw [hsc, hD, mul_zero]
    have hsd0 : sideC a b d = 0 := by rw [hsd, hD, mul_zero]
    have hcc := (sideC_eq_zero_iff ha hb hc hc1 hab).mp hsc0
    have hdd := (sideC_eq_zero_iff ha hb hd0 hd hab).mp hsd0
    have hcc' : c = a ∨ c = b := by
      rcases hcc with h | h | h
      · exact (ne_of_lt hab h).elim
      · exact Or.inl h
      · exact Or.inr h
    have hdd' : d = a ∨ d = b := by
      rcases hdd with h | h | h
      · exact (ne_of_lt hab h).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hcc' with hcc | hcc
    · rcases hdd' with hdd | hdd
      · exfalso
        rw [hcc, hdd] at hinter
        have hz : s • ((boundaryPoint b : ℂ) - boundaryPoint a) = 0 := by
          calc
            s • ((boundaryPoint b : ℂ) - boundaryPoint a) =
                ((1 - s) • (boundaryPoint a : ℂ) + s • boundaryPoint b) -
                  boundaryPoint a := by module
            _ = ((1 - t) • (boundaryPoint a : ℂ) + t • boundaryPoint a) -
                  boundaryPoint a := by rw [hinter]
            _ = 0 := by module
        exact hu (smul_eq_zero.mp hz |>.resolve_left (ne_of_gt hs))
      · exact Or.inl (by rw [hcc, hdd])
    · rcases hdd' with hdd | hdd
      · exact Or.inl (by
          rw [hcc, hdd]
          ext z
          change _ ∈ segment ℝ _ _ ↔ _ ∈ segment ℝ _ _
          rw [segment_symm])
      · exfalso
        rw [hcc, hdd] at hinter
        have hz : (1 - s) • ((boundaryPoint b : ℂ) - boundaryPoint a) = 0 := by
          calc
            (1 - s) • ((boundaryPoint b : ℂ) - boundaryPoint a) =
                boundaryPoint b -
                  ((1 - s) • (boundaryPoint a : ℂ) + s • boundaryPoint b) := by module
            _ = boundaryPoint b -
                  ((1 - t) • (boundaryPoint b : ℂ) + t • boundaryPoint b) := by rw [hinter]
            _ = 0 := by module
        exact hu (smul_eq_zero.mp hz |>.resolve_left (sub_ne_zero.mpr (ne_of_gt hs1)))
  · right
    have habrel : (a < c ∧ c < b) ∨ (a < d ∧ d < b) := by
      have hsignc := (sideC_pos_iff ha hb hc hc1 hab)
      have hsignd := (sideC_pos_iff ha hb hd0 hd hab)
      change sideC a b c = -t * D at hsc
      change sideC a b d = (1 - t) * D at hsd
      rcases lt_or_gt_of_ne hD with hDneg | hDpos
      · exact Or.inl (hsignc.mp (by nlinarith))
      · exact Or.inr (hsignd.mp (by nlinarith))
    have hcdrel : (c < a ∧ a < d) ∨ (c < b ∧ b < d) := by
      have hsigna := (sideC_pos_iff hc hd ha ha1 hcd)
      have hsignb := (sideC_pos_iff hc hd hb0 hb hcd)
      change sideC c d a = s * D at hsa
      change sideC c d b = -(1 - s) * D at hsb
      rcases lt_or_gt_of_ne hD with hDneg | hDpos
      · exact Or.inr (hsignb.mp (by nlinarith))
      · exact Or.inl (hsigna.mp (by nlinarith))
    rcases habrel with hac | had
    · rcases hcdrel with hca | hcb
      · exact False.elim ((not_lt_of_ge (le_of_lt hac.1)) hca.1)
      · exact Or.inl ⟨hac.1, hac.2, hcb.2⟩
    · rcases hcdrel with hca | hcb
      · exact Or.inr ⟨hca.1, hca.2, had.2⟩
      · exact False.elim ((lt_irrefl d (had.2.trans hcb.2)))

private theorem labelTime_pos {n : ℕ} (i : Fin n) : 0 < (labelTime i : ℝ) := by
  exact div_pos (by positivity) (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)

private theorem labelTime_lt_iff {n : ℕ} {i j : Fin n} :
    labelTime i < labelTime j ↔ i < j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  change ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) < ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) ↔ i < j
  rw [div_lt_div_iff_of_pos_right hn]
  constructor
  · intro h
    have h' : i.1 + 1 < j.1 + 1 := by exact_mod_cast h
    exact Nat.lt_of_succ_lt_succ h'
  · intro h
    exact_mod_cast Nat.succ_lt_succ h

private theorem nonCrossingPair_reverse_left {a b c d : unitInterval} :
    NonCrossingPair (b, a) (c, d) → NonCrossingPair (a, b) (c, d) := by
  rintro (h | h)
  · apply Or.inl
    calc
      chord a b = chord b a := by
        ext z
        change _ ∈ segment ℝ _ _ ↔ _ ∈ segment ℝ _ _
        rw [segment_symm]
      _ = chord c d := h
  · apply Or.inr
    rw [Set.disjoint_left] at h ⊢
    intro z hza hzq
    exact h (by
      change (z : ℂ) ∈ openSegment ℝ (boundaryPoint b : ℂ) (boundaryPoint a : ℂ)
      rw [openSegment_symm]
      exact hza) hzq

private theorem nonCrossingPair_reverse_right {a b c d : unitInterval} :
    NonCrossingPair (a, b) (d, c) → NonCrossingPair (a, b) (c, d) := by
  intro h
  exact NonCrossingPair.symm (nonCrossingPair_reverse_left (NonCrossingPair.symm h))

private theorem nonCrossingPair_degenerate_left (a : unitInterval)
    (q : unitInterval × unitInterval) :
    NonCrossingPair (a, a) q := by
  by_cases h : chord a a = chord q.1 q.2
  · exact Or.inl h
  apply Or.inr
  rw [Set.disjoint_left]
  intro z hza hzq
  apply h
  have hz : z = boundaryPoint a := by
    apply Subtype.ext
    simpa [openChord] using hza
  have hne : (boundaryPoint q.1 : ℂ) = boundaryPoint q.2 := by
    by_contra hne
    change (z : ℂ) ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) at hzq
    rcases hzq with ⟨u, v, hu, hv, huv, heq⟩
    have hlt := norm_combo_lt_of_ne
      (show ‖(boundaryPoint q.1 : ℂ)‖ ≤ 1 by simp [boundaryPoint, Complex.norm_exp])
      (show ‖(boundaryPoint q.2 : ℂ)‖ ≤ 1 by simp [boundaryPoint, Complex.norm_exp])
      hne hu hv huv
    rw [heq, hz] at hlt
    have hnorm : ‖(boundaryPoint a : ℂ)‖ = 1 := by simp [boundaryPoint, Complex.norm_exp]
    rw [hnorm] at hlt
    exact lt_irrefl 1 hlt
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) at hzq
  rw [hne, openSegment_same] at hzq
  have hqa : (boundaryPoint q.2 : ℂ) = boundaryPoint a := by rw [← hz]; exact hzq.symm
  ext x
  change (x : ℂ) ∈ segment ℝ (boundaryPoint a : ℂ) (boundaryPoint a : ℂ) ↔
    (x : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
  rw [hne, hqa]

private theorem oriented_nonCrossingPair {n : ℕ} (P : BGW.Combinatorics.NonCrossingPartition n)
    {a b c d : unitInterval} {i i' j j' : Fin n}
    (hab : a < b) (hcd : c < d)
    (hai : a = labelTime i) (hbi : b = labelTime i')
    (hcj : c = labelTime j) (hdj : d = labelTime j')
    (hi : P.1.part i = P.1.part i') (hj : P.1.part j = P.1.part j')
    (hi' : i' = cyclicSuccessor (P.1.part i) i ∨ i = cyclicSuccessor (P.1.part i') i')
    (hj' : j' = cyclicSuccessor (P.1.part j) j ∨ j = cyclicSuccessor (P.1.part j') j') :
    NonCrossingPair (a, b) (c, d) := by
  by_cases heq : chord a b = chord c d
  · exact Or.inl heq
  apply Or.inr
  rw [Set.disjoint_left]
  intro z hza hzc
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) at hza
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint c : ℂ) (boundaryPoint d : ℂ) at hzc
  rw [openSegment_eq_image] at hza hzc
  obtain ⟨s, ⟨hs, hs1⟩, hzs⟩ := hza
  obtain ⟨t, ⟨ht, ht1⟩, hzt⟩ := hzc
  have hi_mem : i ∈ P.1.part i := P.1.mem_part_self.mpr (Finset.mem_univ i)
  have hi'_mem : i' ∈ P.1.part i := by
    rcases hi' with h | h
    · rw [h]
      exact cyclicSuccessor_mem ⟨i, hi_mem⟩ i
    · exact hi ▸ P.1.mem_part_self.mpr (Finset.mem_univ i')
  have hj_mem : j ∈ P.1.part j := P.1.mem_part_self.mpr (Finset.mem_univ j)
  have hj'_mem : j' ∈ P.1.part j := by
    rcases hj' with h | h
    · rw [h]
      exact cyclicSuccessor_mem ⟨j, hj_mem⟩ j
    · exact hj ▸ P.1.mem_part_self.mpr (Finset.mem_univ j')
  have hgeom := chord_eq_or_alternating
    (show 0 < (a : ℝ) by rw [hai]; exact labelTime_pos i)
    (show (b : ℝ) ≤ 1 from b.2.2)
    (show 0 < (c : ℝ) by rw [hcj]; exact labelTime_pos j)
    (show (d : ℝ) ≤ 1 from d.2.2)
    hab hcd hs hs1 ht ht1 (hzs.trans hzt.symm)
  rcases hgeom with heq' | hac | hca
  · exact (heq heq').elim
  · have hij : i < j := labelTime_lt_iff.mp (by rw [← hai, ← hcj]; exact hac.1)
    have hji : j < i' := labelTime_lt_iff.mp (by rw [← hcj, ← hbi]; exact hac.2.1)
    have hid : i' < j' := labelTime_lt_iff.mp (by rw [← hbi, ← hdj]; exact hac.2.2)
    by_cases hBC : P.1.part i = P.1.part j
    · have hj_in : j ∈ P.1.part i := hBC ▸ hj_mem
      rcases hi' with hsi | hsi
      · have hgt : ((P.1.part i).filter fun k => i < k).Nonempty :=
          ⟨j, Finset.mem_filter.mpr ⟨hj_in, hij⟩⟩
        have hle : cyclicSuccessor (P.1.part i) i ≤ j := by
          rw [cyclicSuccessor_of_exists_gt hgt]
          exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj_in, hij⟩)
        rw [← hsi] at hle
        exact (not_le_of_gt hji hle)
      · by_cases hgt : ((P.1.part i').filter fun k => i' < k).Nonempty
        · have hlt : i' < i := by
            rw [hsi, cyclicSuccessor_of_exists_gt hgt]
            exact (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
          have hh : i < i' := by rw [hai, hbi] at hab; exact labelTime_lt_iff.mp hab
          exact (not_lt_of_ge (le_of_lt hh)) hlt
        · have hle : j' ≤ i' := by
            by_contra hlt
            apply hgt
            exact ⟨j', Finset.mem_filter.mpr ⟨hi ▸ hBC ▸ hj'_mem, lt_of_not_ge hlt⟩⟩
          exact (not_le_of_gt hid hle)
    · exact hBC (P.2 (P.1.part i) (P.1.part_mem.mpr (Finset.mem_univ i))
        (P.1.part j) (P.1.part_mem.mpr (Finset.mem_univ j)) i j i' j'
        hij hji hid hi_mem hi'_mem hj_mem hj'_mem)
  · have hji : j < i := labelTime_lt_iff.mp (by rw [← hcj, ← hai]; exact hca.1)
    have hij : i < j' := labelTime_lt_iff.mp (by rw [← hai, ← hdj]; exact hca.2.1)
    have hjd : j' < i' := labelTime_lt_iff.mp (by rw [← hdj, ← hbi]; exact hca.2.2)
    by_cases hBC : P.1.part i = P.1.part j
    · have hi_in : i ∈ P.1.part j := hBC.symm ▸ hi_mem
      rcases hj' with hsj | hsj
      · have hgt : ((P.1.part j).filter fun k => j < k).Nonempty :=
          ⟨i, Finset.mem_filter.mpr ⟨hi_in, hji⟩⟩
        have hle : cyclicSuccessor (P.1.part j) j ≤ i := by
          rw [cyclicSuccessor_of_exists_gt hgt]
          exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hi_in, hji⟩)
        rw [← hsj] at hle
        exact (not_le_of_gt hij hle)
      · by_cases hgt : ((P.1.part j').filter fun k => j' < k).Nonempty
        · have hlt : j' < j := by
            rw [hsj, cyclicSuccessor_of_exists_gt hgt]
            exact (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
          exact (not_lt_of_ge (le_of_lt (labelTime_lt_iff.mp (by
            rw [hcj, hdj] at hcd
            exact hcd)))) hlt
        · have hle : i' ≤ j' := by
            by_contra hlt
            apply hgt
            exact ⟨i', Finset.mem_filter.mpr ⟨(hBC.trans hj) ▸ hi'_mem, lt_of_not_ge hlt⟩⟩
          exact (not_le_of_gt hjd hle)
    · exact hBC (P.2 (P.1.part j) (P.1.part_mem.mpr (Finset.mem_univ j))
        (P.1.part i) (P.1.part_mem.mpr (Finset.mem_univ i)) j i j' i'
        hji hij hjd hj_mem hj'_mem hi_mem hi'_mem).symm

private theorem unoriented_nonCrossingPair {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) {i i' j j' : Fin n}
    (hi : P.1.part i = P.1.part i') (hj : P.1.part j = P.1.part j')
    (hi' : i' = cyclicSuccessor (P.1.part i) i)
    (hj' : j' = cyclicSuccessor (P.1.part j) j) :
    NonCrossingPair (labelTime i, labelTime i') (labelTime j, labelTime j') := by
  by_cases hpi : labelTime i = labelTime i'
  · rw [hpi]
    exact nonCrossingPair_degenerate_left _ _
  by_cases hqi : labelTime j = labelTime j'
  · rw [hqi]
    exact NonCrossingPair.symm (nonCrossingPair_degenerate_left _ _)
  rcases lt_or_gt_of_ne hpi with hi_pos | hi_rev
  · rcases lt_or_gt_of_ne hqi with hj_pos | hj_rev
    · exact oriented_nonCrossingPair P hi_pos hj_pos rfl rfl rfl rfl hi hj
        (Or.inl hi') (Or.inl hj')
    · exact nonCrossingPair_reverse_right
        (oriented_nonCrossingPair P hi_pos hj_rev rfl rfl rfl rfl hi hj.symm
          (Or.inl hi') (Or.inr hj'))
  · rcases lt_or_gt_of_ne hqi with hj_pos | hj_rev
    · exact nonCrossingPair_reverse_left
        (oriented_nonCrossingPair P hi_rev hj_pos rfl rfl rfl rfl hi.symm hj
          (Or.inr hi') (Or.inl hj'))
    · exact nonCrossingPair_reverse_left (nonCrossingPair_reverse_right
        (oriented_nonCrossingPair P hi_rev hj_rev rfl rfl rfl rfl hi.symm hj.symm
          (Or.inr hi') (Or.inr hj')))

private theorem part_cyclicSuccessor {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) (i : Fin n) :
    P.1.part i = P.1.part (cyclicSuccessor (P.1.part i) i) := by
  apply Eq.symm
  apply (P.1.mem_part_iff_part_eq_part
    (Finset.mem_univ (cyclicSuccessor (P.1.part i) i)) (Finset.mem_univ i)).mp
  exact cyclicSuccessor_mem ⟨i, P.1.mem_part_self.mpr (Finset.mem_univ i)⟩ i

private theorem finiteChordPair_nonCrossing {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) (i j : Fin n) :
    NonCrossingPair (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))
      (labelTime j, labelTime (cyclicSuccessor (P.1.part j) j)) := by
  generalize hi' : cyclicSuccessor (P.1.part i) i = i'
  generalize hj' : cyclicSuccessor (P.1.part j) j = j'
  have hi : P.1.part i = P.1.part i' := by
    rw [← hi']
    exact part_cyclicSuccessor P i
  have hj : P.1.part j = P.1.part j' := by
    rw [← hj']
    exact part_cyclicSuccessor P j
  exact unoriented_nonCrossingPair P hi hj hi'.symm hj'.symm

/-- Consecutive-block chords in a finite noncrossing partition have no transverse crossings. -/
theorem nonCrossingFamily_finiteChordRelation {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) :
    NonCrossingFamily (finiteChordRelation P) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩
  exact finiteChordPair_nonCrossing P i j

/-- The compact realization of a finite noncrossing partition is a geodesic lamination. -/
theorem isGeodesicLamination_finiteCompacts {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) :
    IsGeodesicLamination (finiteCompacts P) :=
  isGeodesicLamination_codedCompactsOfRelation (nonCrossingFamily_finiteChordRelation P)

end BGW.Laminations
