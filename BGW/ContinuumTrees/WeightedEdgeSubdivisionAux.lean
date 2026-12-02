/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.ContourInterpolation
public import BGW.ContinuumTrees.Coding
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary analysis for finite-grid interpolation

These namespaced helpers evaluate a polygonal function on its grid, describe it between adjacent
grid points, and identify interval minima from discrete lower bounds and attaining points.
All declarations in `BGW.ContinuumTrees.WeightedEdgeSubdivisionAux` are implementation
helpers of `BGW.ContinuumTrees.WeightedEdgeSubdivision` and have no stable API.
-/

@[expose] public section

open Metric Set

namespace BGW.ContinuumTrees.WeightedEdgeSubdivisionAux

/-- Time of a grid point for an arbitrary list of values. -/
noncomputable def gridTime (values : List ℝ) (i : Fin values.length) : unitInterval :=
  ⟨(i : ℝ) / (max (values.length - 1) 1 : ℕ), by
    have hden : (0 : ℝ) < (max (values.length - 1) 1 : ℕ) := by
      exact_mod_cast (show 0 < max (values.length - 1) 1 from
        lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hden.le
    · apply (div_le_one₀ hden).mpr
      have hi : i.val ≤ values.length - 1 := by omega
      exact_mod_cast hi.trans (le_max_left _ _)⟩

/-- Polygonal interpolation of an arbitrary finite list of real values. -/
noncomputable def gridInterp (values : List ℝ) : C(unitInterval, ℝ) where
  toFun s := ∑ i : Fin values.length, values[i.val] *
    max 0 (1 - |((values.length - 1 : ℕ) : ℝ) * (s : ℝ) - (i : ℝ)|)
  continuous_toFun := by fun_prop

/-- Multiplying grid time by the traversal duration recovers the grid index. -/
theorem duration_mul_gridTime (values : List ℝ) (i : Fin values.length) :
    ((values.length - 1 : ℕ) : ℝ) * (gridTime values i : ℝ) = (i : ℝ) := by
  have hi : i.val ≤ values.length - 1 := by omega
  by_cases hN : values.length - 1 = 0
  · have hi0 : i.val = 0 := by omega
    simp [gridTime, hi0]
  · have hNpos : 1 ≤ values.length - 1 := by omega
    have hNr : ((values.length - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN
    change ((values.length - 1 : ℕ) : ℝ) *
      ((i : ℝ) / (max (values.length - 1) 1 : ℕ)) = _
    rw [max_eq_left hNpos]
    exact mul_div_cancel₀ _ hNr

private theorem hat_at_integer (i j : ℕ) :
    max (0 : ℝ) (1 - |(i : ℝ) - j|) = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    simp
  · rw [ite_eq_right hji]
    apply max_eq_left
    have hgap : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne (Ne.symm hji) with hij | hji'
      · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji'
        rw [abs_of_nonneg (by linarith)]
        linarith
    linarith

/-- Grid interpolation takes the listed value at every grid time. -/
@[local simp] theorem gridInterp_gridTime (values : List ℝ) (i : Fin values.length) :
    gridInterp values (gridTime values i) = values[i.val] := by
  change (∑ j : Fin values.length, values[j.val] *
    max 0 (1 - |((values.length - 1 : ℕ) : ℝ) * (gridTime values i : ℝ) - (j : ℝ)|)) = _
  simp_rw [duration_mul_gridTime, hat_at_integer]
  have heq (j : Fin values.length) : (j.val = i.val) ↔ j = i := Fin.val_inj
  simp only [heq]
  simp

private theorem hat_on_segment (x : ℝ) (i j : ℕ) (hlo : (i : ℝ) ≤ x)
    (hhi : x ≤ (i : ℝ) + 1) :
    max 0 (1 - |x - j|) =
      if j = i then 1 - (x - i) else if j = i + 1 then x - i else 0 := by
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact max_eq_right (by linarith)
  · rw [ite_eq_right hji]
    by_cases hjnext : j = i + 1
    · subst j
      rw [ite_eq_left rfl]
      have heq : 1 - |x - ((i + 1 : ℕ) : ℝ)| = x - i := by
        simp only [Nat.cast_add, Nat.cast_one]
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [heq]
      exact max_eq_right (sub_nonneg.mpr hlo)
    · rw [ite_eq_right hjnext]
      apply max_eq_left
      have hgap : (1 : ℝ) ≤ |x - j| := by
        rcases lt_or_gt_of_ne hji with hjlt | hjgt
        · have hjiR : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hjlt
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hnext : i + 2 ≤ j := by omega
          have hjiR : (i : ℝ) + 2 ≤ j := by exact_mod_cast hnext
          rw [abs_of_nonpos (by linarith)]
          linarith
      linarith

/-- Between consecutive grid times, interpolation is affine in its two endpoint values. -/
theorem gridInterp_on_segment (values : List ℝ) (i : ℕ) (s : unitInterval)
    (hi : i + 1 < values.length)
    (hlo : (i : ℝ) ≤ ((values.length - 1 : ℕ) : ℝ) * (s : ℝ))
    (hhi : ((values.length - 1 : ℕ) : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1) :
    let θ := ((values.length - 1 : ℕ) : ℝ) * (s : ℝ) - i
    gridInterp values s = (1 - θ) * values[i]'(by omega) + θ * values[i + 1]'hi := by
  classical
  let a : Fin values.length := ⟨i, by omega⟩
  let b : Fin values.length := ⟨i + 1, hi⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    dsimp [a, b] at this
    omega
  have hca (j : Fin values.length) : j.val = i ↔ j = a :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hcb (j : Fin values.length) : j.val = i + 1 ↔ j = b :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  let x : ℝ := ((values.length - 1 : ℕ) : ℝ) * (s : ℝ)
  change (∑ j : Fin values.length,
    values[j.val] * max 0 (1 - |x - (j : ℝ)|)) = _
  simp_rw [hat_on_segment x i _ hlo hhi, hca, hcb]
  have hterm (j : Fin values.length) :
      values[j.val] *
        (if j = a then 1 - (x - i) else if j = b then x - i else 0) =
      (if j = a then values[a.val] * (1 - (x - i)) else 0) +
        (if j = b then values[b.val] * (x - i) else 0) := by
    by_cases hja : j = a
    · subst j
      simp [hab]
    · by_cases hjb : j = b
      · subst j
        simp [hja]
      · simp [hja, hjb]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [a, b, x, mul_comm]

private theorem monotone_gridTime (values : List ℝ) : Monotone (gridTime values) := by
  intro a b hab
  change (a : ℝ) / (max (values.length - 1) 1 : ℕ) ≤
    (b : ℝ) / (max (values.length - 1) 1 : ℕ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _)

private theorem lower_bound_gridInterp_between (values : List ℝ)
    (a b : Fin values.length) (hab : a ≤ b) (d : ℝ)
    (hlower : ∀ k : Fin values.length, a.val ≤ k.val → k.val ≤ b.val →
      d ≤ values[k.val])
    (s : unitInterval) (hs : s ∈ Set.uIcc (gridTime values a) (gridTime values b)) :
    d ≤ gridInterp values s := by
  rcases eq_or_lt_of_le hab with rfl | hablt
  · have hs' : s = gridTime values a := by simpa using hs
    subst s
    rw [gridInterp_gridTime]
    exact hlower a le_rfl le_rfl
  · have htimes : gridTime values a ≤ gridTime values b := monotone_gridTime values hab
    rw [Set.uIcc_of_le htimes] at hs
    by_cases hsb : s = gridTime values b
    · subst s
      rw [gridInterp_gridTime]
      exact hlower b hab le_rfl
    · have hsblt : s < gridTime values b := lt_of_le_of_ne hs.2 hsb
      have hN : 0 < values.length - 1 := by
        have ha : a.val < b.val := hablt
        have hb := b.isLt
        omega
      have hNR : (0 : ℝ) < ((values.length - 1 : ℕ) : ℝ) := by exact_mod_cast hN
      let x : ℝ := ((values.length - 1 : ℕ) : ℝ) * (s : ℝ)
      have hax : (a.val : ℝ) ≤ x := by
        calc
          (a.val : ℝ) = ((values.length - 1 : ℕ) : ℝ) * (gridTime values a : ℝ) :=
            (duration_mul_gridTime values a).symm
          _ ≤ x := mul_le_mul_of_nonneg_left hs.1 hNR.le
      have hxb : x < (b.val : ℝ) := by
        calc
          x < ((values.length - 1 : ℕ) : ℝ) * (gridTime values b : ℝ) :=
            mul_lt_mul_of_pos_left hsblt hNR
          _ = (b.val : ℝ) := duration_mul_gridTime values b
      have hx0 : 0 ≤ x := (Nat.cast_nonneg a.val).trans hax
      let k : ℕ := Nat.floor x
      have hak : a.val ≤ k := Nat.le_floor hax
      have hkb : k < b.val := (Nat.floor_lt hx0).mpr hxb
      have hk : k + 1 < values.length := lt_of_le_of_lt (Nat.succ_le_of_lt hkb) b.isLt
      have hxlo : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hxhi : x ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one x).le
      have hd0 : d ≤ values[k]'(by omega) :=
        hlower ⟨k, by omega⟩ (by change a.val ≤ k; exact hak)
          (by change k ≤ b.val; exact hkb.le)
      have hd1 : d ≤ values[k + 1]'hk :=
        hlower ⟨k + 1, hk⟩ (by change a.val ≤ k + 1; omega)
          (by change k + 1 ≤ b.val; omega)
      have hlinear := gridInterp_on_segment values k s hk hxlo hxhi
      calc
        d = (1 - (x - k)) * d + (x - k) * d := by ring
        _ ≤ (1 - (x - k)) * values[k]'(by omega) + (x - k) * values[k + 1]'hk :=
          add_le_add (mul_le_mul_of_nonneg_left hd0 (by linarith))
            (mul_le_mul_of_nonneg_left hd1 (by linarith))
        _ = gridInterp values s := hlinear.symm

/-- A discrete lower bound and an attaining grid point determine a continuous interval minimum. -/
theorem intervalMin_gridTime_eq (values : List ℝ) (a b : Fin values.length) (d : ℝ)
    (hlower : ∀ k : Fin values.length,
      min a.val b.val ≤ k.val → k.val ≤ max a.val b.val → d ≤ values[k.val])
    (hattain : ∃ k : Fin values.length, min a.val b.val ≤ k.val ∧
      k.val ≤ max a.val b.val ∧ values[k.val] = d) :
    Coding.intervalMin (gridInterp values) (gridTime values a) (gridTime values b) = d := by
  apply le_antisymm
  · obtain ⟨k, hklo, hkhi, hkd⟩ := hattain
    have htime : gridTime values k ∈ Set.uIcc (gridTime values a) (gridTime values b) := by
      rcases le_total a b with hab | hba
      · have habv : a.val ≤ b.val := hab
        apply Set.mem_uIcc_of_le
        · exact monotone_gridTime values (by
            change a.val ≤ k.val
            simpa only [min_eq_left habv] using hklo)
        · exact monotone_gridTime values (by
            change k.val ≤ b.val
            simpa only [max_eq_right habv] using hkhi)
      · have hbav : b.val ≤ a.val := hba
        apply Set.mem_uIcc_of_ge
        · exact monotone_gridTime values (by
            change b.val ≤ k.val
            simpa only [min_eq_right hbav] using hklo)
        · exact monotone_gridTime values (by
            change k.val ≤ a.val
            simpa only [max_eq_left hbav] using hkhi)
    calc
      Coding.intervalMin (gridInterp values) (gridTime values a) (gridTime values b) ≤
          gridInterp values (gridTime values k) := Coding.intervalMin_le _ _ _ htime
      _ = d := by rw [gridInterp_gridTime, hkd]
  · apply Coding.le_intervalMin
    intro s hs
    rcases le_total a b with hab | hba
    · have habv : a.val ≤ b.val := hab
      apply lower_bound_gridInterp_between values a b hab d ?_ s hs
      intro k hak hkb
      apply hlower k
      · simpa only [min_eq_left habv] using hak
      · simpa only [max_eq_right habv] using hkb
    · have hbav : b.val ≤ a.val := hba
      rw [Set.uIcc_comm] at hs
      apply lower_bound_gridInterp_between values b a hba d ?_ s hs
      intro k hbk hka
      apply hlower k
      · simpa only [min_eq_right hbav] using hbk
      · simpa only [max_eq_left hbav] using hka

/-- On one grid segment, the coded distance is the absolute difference of the two values. -/
theorem codingDist_gridInterp_of_segment (values : List ℝ) (i : ℕ)
    (hi : i + 1 < values.length) (s s' : unitInterval)
    (hs : (i : ℝ) ≤ ((values.length - 1 : ℕ) : ℝ) * (s : ℝ) ∧
      ((values.length - 1 : ℕ) : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1)
    (hs' : (i : ℝ) ≤ ((values.length - 1 : ℕ) : ℝ) * (s' : ℝ) ∧
      ((values.length - 1 : ℕ) : ℝ) * (s' : ℝ) ≤ (i : ℝ) + 1) :
    Coding.codingDist (gridInterp values) s s' =
      |gridInterp values s - gridInterp values s'| := by
  have hN0 : (0 : ℝ) ≤ ((values.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hval : ∀ r : unitInterval, (i : ℝ) ≤ ((values.length - 1 : ℕ) : ℝ) * (r : ℝ) →
      ((values.length - 1 : ℕ) : ℝ) * (r : ℝ) ≤ (i : ℝ) + 1 →
      gridInterp values r = values[i]'(by omega) +
        (((values.length - 1 : ℕ) : ℝ) * (r : ℝ) - i) *
          (values[i + 1]'hi - values[i]'(by omega)) := by
    intro r h1 h2
    have h := gridInterp_on_segment values i r hi h1 h2
    dsimp only at h
    rw [h]
    ring
  have hmin : Coding.intervalMin (gridInterp values) s s' =
      min (gridInterp values s) (gridInterp values s') := by
    apply le_antisymm
    · exact le_min (Coding.intervalMin_le_left _ _ _) (Coding.intervalMin_le_right _ _ _)
    · apply Coding.le_intervalMin
      intro r hr
      rw [hval s hs.1 hs.2, hval s' hs'.1 hs'.2]
      rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (s : ℝ) ≤ r := h1
        have h2' : (r : ℝ) ≤ s' := h2
        have m1 := mul_le_mul_of_nonneg_left h1' hN0
        have m2 := mul_le_mul_of_nonneg_left h2' hN0
        rw [hval r (by linarith [hs.1]) (by linarith [hs'.2])]
        rcases le_total 0 (values[i + 1]'hi - values[i]'(by omega)) with hd | hd
        · exact min_le_of_left_le (by nlinarith)
        · exact min_le_of_right_le (by nlinarith)
      · have h1' : (s' : ℝ) ≤ r := h1
        have h2' : (r : ℝ) ≤ s := h2
        have m1 := mul_le_mul_of_nonneg_left h1' hN0
        have m2 := mul_le_mul_of_nonneg_left h2' hN0
        rw [hval r (by linarith [hs'.1]) (by linarith [hs.2])]
        rcases le_total 0 (values[i + 1]'hi - values[i]'(by omega)) with hd | hd
        · exact min_le_of_right_le (by nlinarith)
        · exact min_le_of_left_le (by nlinarith)
  rw [Coding.codingDist, hmin]
  rcases le_total (gridInterp values s) (gridInterp values s') with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

end BGW.ContinuumTrees.WeightedEdgeSubdivisionAux
