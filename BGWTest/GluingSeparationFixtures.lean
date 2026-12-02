/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

import BGW.ContinuumTrees.GluingSeparation

/-!
# Embedded fixtures for the infinite-gluing separation tests

This module proves the intrinsic metric and the non-binary counterexample for the shrinking
broom. It also supplies plane-coordinate and four-point lemmas for the binary comb.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace BrownianLooptreeGluingSeparation

open BGW.MetricMeasure BGW.ContinuumTrees.RealTree

/-- The Euclidean plane, represented as the `L²` product of two copies of `ℝ`. -/
abbrev Plane := PiLp 2 fun _ : Fin 2 ↦ ℝ

/-- The point of the Euclidean plane with coordinates `x` and `y`. -/
def plane (x y : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)

@[simp] theorem plane_apply_zero (x y : ℝ) : plane x y 0 = x := by
  simp [plane]

@[simp] theorem plane_apply_one (x y : ℝ) : plane x y 1 = y := by
  simp [plane]

private theorem continuousAt_plane {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {a : α} (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun z ↦ plane (f z) (g z)) a := by
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
  apply continuousAt_pi.2
  intro i
  by_cases hi : i = 0
  · simpa [hi] using hf
  · fin_cases i <;> simp_all

theorem continuous_plane {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ plane (f z) (g z)) :=
  continuous_iff_continuousAt.2 fun _a ↦
    continuousAt_plane hf.continuousAt hg.continuousAt

/-- The shrinking scale `1 / (n + 1)` used by the embedded comb and broom. -/
noncomputable def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

theorem radius_nonneg (n : ℕ) : 0 ≤ radius n := (radius_pos n).le

theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  rw [radius, div_le_iff₀ (by positivity)]
  simp

private theorem continuous_radius : Continuous radius :=
  continuous_of_discreteTopology

theorem tendsto_radius : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem unit_mul_radius_le {r : ℕ → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1) (n : ℕ) (t : unitInterval) :
    |t.1 * r n ^ k| ≤ r n := by
  rw [abs_of_nonneg (mul_nonneg t.2.1 (pow_nonneg (hr0 _) _))]
  calc
    t.1 * r n ^ k ≤ 1 * r n :=
      mul_le_mul t.2.2 (pow_le_of_le_one (hr0 _) (hr1 _) hk)
        (pow_nonneg (hr0 _) _) zero_le_one
    _ = r n := one_mul _

private noncomputable def broomArm (n : ℕ) (t : unitInterval) : Plane :=
  plane (t.1 * radius n) (t.1 * radius n ^ 2)

private theorem continuous_broomArm : Continuous (Function.uncurry broomArm) := by
  apply continuous_plane
  · exact continuous_subtype_val.comp continuous_snd |>.mul
      (continuous_radius.comp continuous_fst)
  · exact continuous_subtype_val.comp continuous_snd |>.mul
      (continuous_radius.comp continuous_fst |>.pow 2)

private def broomSet : Set Plane :=
  insert (plane 0 0) (Set.range (Function.uncurry broomArm))

theorem dist_plane_zero_le (x y : ℝ) :
    dist (plane x y) (plane 0 0) ≤ |x| + |y| := by
  rw [PiLp.dist_eq_of_L2]
  apply (Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).2
  simp only [Fin.sum_univ_two, plane_apply_zero, plane_apply_one, Real.dist_eq,
    sub_zero, sq_abs]
  nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

private theorem tendsto_broom_cocompact :
    Tendsto (Function.uncurry broomArm) (cocompact (ℕ × unitInterval)) (𝓝 (plane 0 0)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_radius.eventually (gt_mem_nhds (half_pos hε)))
  refine hasBasis_cocompact.mem_iff.2 ⟨Set.Iic N ×ˢ Set.univ,
    (Set.finite_le_nat N).isCompact.prod isCompact_univ, ?_⟩
  rintro ⟨n, t⟩ hn
  have hNn : N < n := by simpa using hn
  have hr := hN n hNn.le
  have h1 := unit_mul_radius_le (r := radius) (k := 1) one_ne_zero
    radius_nonneg radius_le_one n t
  have h2 := unit_mul_radius_le (r := radius) (k := 2) two_ne_zero
    radius_nonneg radius_le_one n t
  have hd := dist_plane_zero_le (t.1 * radius n) (t.1 * radius n ^ 2)
  change dist (broomArm n t) (plane 0 0) < ε
  exact hd.trans_lt (by simp only [pow_one] at h1; linarith)

private theorem isCompact_broomSet : IsCompact broomSet :=
  tendsto_broom_cocompact.isCompact_insert_range_of_cocompact continuous_broomArm

private abbrev Broom := ↥broomSet

private noncomputable def broomPt (n : ℕ) (t : unitInterval) : Broom :=
  ⟨broomArm n t, Or.inr ⟨(n, t), rfl⟩⟩

private theorem broom_exists_repr (u : Broom) :
    ∃ z : ℕ × unitInterval, broomPt z.1 z.2 = u := by
  rcases u.property with hu | ⟨z, hz⟩
  · exact ⟨(0, 0), Subtype.ext (by simpa [broomPt, broomArm, plane] using hu.symm)⟩
  · exact ⟨z, Subtype.ext hz⟩

private noncomputable def broomRep (u : Broom) : ℕ × unitInterval :=
  Classical.choose (broom_exists_repr u)

private theorem broomRep_spec (u : Broom) : broomPt (broomRep u).1 (broomRep u).2 = u :=
  Classical.choose_spec (broom_exists_repr u)

theorem radius_injective : Function.Injective radius := by
  intro n m h
  unfold radius at h
  have hd : (n : ℝ) + 1 = (m : ℝ) + 1 := by
    have hi := congrArg Inv.inv h
    simpa only [one_div, inv_inv] using hi
  have hd' : (n : ℝ) = (m : ℝ) := add_right_cancel hd
  exact_mod_cast hd'

theorem radius_antitone {n m : ℕ} (h : n ≤ m) : radius m ≤ radius n := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

private theorem radius_gap (n : ℕ) :
    radius n - radius (n + 1) = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
  rw [radius, radius]
  field_simp
  push_cast
  ring

theorem radius_gap_pos (n : ℕ) : 0 < radius n - radius (n + 1) := by
  rw [radius_gap]
  positivity

private theorem radius_gap_antitone (n : ℕ) :
    radius (n + 1) - radius (n + 1 + 1) ≤ radius n - radius (n + 1) := by
  rw [radius_gap, radius_gap]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.mul_le_mul (show n + 1 ≤ n + 1 + 1 by omega)
    (show n + 2 ≤ n + 1 + 2 by omega)

theorem radius_gap_le {n m : ℕ} (h : n ≠ m) :
    radius n - radius (n + 1) ≤ |radius n - radius m| := by
  rcases Nat.lt_or_gt_of_ne h with hnm | hmn
  · rw [abs_of_nonneg (sub_nonneg.mpr (radius_antitone hnm.le))]
    have hr := radius_antitone (Nat.succ_le_iff.mpr hnm)
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (radius_antitone hmn.le))]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hmk : m ≤ k := Nat.lt_succ_iff.mp hmn
    have hg := radius_gap_antitone k
    have hr := radius_antitone hmk
    linarith

private theorem broomArm_index_near {n : ℕ} {t : unitInterval} (ht : t.1 ≠ 0) :
    ∃ δ > 0, ∀ m s, dist (broomArm m s) (broomArm n t) < δ → m = n ∧ s.1 ≠ 0 := by
  have hcoord (i : Fin 2) : Continuous (fun p : Plane ↦ p i) :=
    (PiLp.continuous_apply 2 _ i)
  have hzero : broomArm n t 0 ≠ 0 := mul_ne_zero ht (radius_pos n).ne'
  let slope (p : Plane) := p 1 / p 0
  have hsl {k : ℕ} {s : unitInterval} (hs : s.1 ≠ 0) :
      slope (broomArm k s) = radius k := by
    simp only [slope, broomArm, plane_apply_one, plane_apply_zero]
    field_simp [hs, (radius_pos k).ne']
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.1
    ((hcoord 1).continuousAt.div (hcoord 0).continuousAt hzero)
    (radius n - radius (n + 1)) (radius_gap_pos n)
  refine ⟨min δ |broomArm n t 0|, lt_min hδ (abs_pos.mpr hzero), ?_⟩
  intro m s h
  have hs : s.1 ≠ 0 := by
    intro hz
    have hc := (PiLp.dist_apply_le (broomArm m s) (broomArm n t) 0).trans_lt
      (h.trans_le (min_le_right _ _))
    simp [broomArm, hz, Real.dist_eq] at hc
  refine ⟨?_, hs⟩
  by_contra hmn
  have hh : dist (slope (broomArm m s)) (slope (broomArm n t)) < _ :=
    hnear (h.trans_le (min_le_left _ _))
  rw [hsl hs, hsl ht, Real.dist_eq, abs_sub_comm] at hh
  exact (not_lt_of_ge (radius_gap_le (Ne.symm hmn))) hh

private theorem broomPt_index_of_ne_zero {n : ℕ} {t : unitInterval} (ht : t.1 ≠ 0) :
    (broomRep (broomPt n t)).1 = n := by
  let z := broomRep (broomPt n t)
  have h := broomRep_spec (broomPt n t)
  have h0 := congrArg (fun p : Broom ↦ p.val 0) h
  have h1 := congrArg (fun p : Broom ↦ p.val 1) h
  have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  change z.2.1 * radius z.1 = t.1 * radius n at h0
  have hzt : z.2.1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h0
    exact (mul_pos ht0 (radius_pos n)).ne' h0.symm
  have hzt0 : 0 < z.2.1 := lt_of_le_of_ne z.2.2.1 (Ne.symm hzt)
  have hprod : 0 < z.2.1 * radius z.1 := mul_pos hzt0 (radius_pos _)
  change z.2.1 * radius z.1 ^ 2 = t.1 * radius n ^ 2 at h1
  have hr : radius z.1 = radius n := by
    apply mul_left_cancel₀ hprod.ne'
    calc
      (z.2.1 * radius z.1) * radius z.1 = z.2.1 * radius z.1 ^ 2 := by ring
      _ = t.1 * radius n ^ 2 := h1
      _ = (z.2.1 * radius z.1) * radius n := by rw [h0]; ring
  exact radius_injective hr

private theorem broomPt_param_of_ne_zero {n : ℕ} {t : unitInterval} (ht : t.1 ≠ 0) :
    (broomRep (broomPt n t)).2 = t := by
  let z := broomRep (broomPt n t)
  have h := broomRep_spec (broomPt n t)
  have h0 := congrArg (fun p : Broom ↦ p.val 0) h
  have hz : z.1 = n := broomPt_index_of_ne_zero ht
  change z.2.1 * radius z.1 = t.1 * radius n at h0
  rw [hz] at h0
  apply Subtype.ext
  exact mul_right_cancel₀ (radius_pos n).ne' h0

private noncomputable def broomWeight (n : ℕ) : ℝ :=
  Real.sqrt (radius n ^ 2 + radius n ^ 4)

private theorem broomWeight_pos (n : ℕ) : 0 < broomWeight n :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos (radius_pos n))
    (pow_nonneg (radius_nonneg n) 4))

private noncomputable def starDist (w : ℕ → ℝ) (u v : ℕ × unitInterval) : ℝ :=
  if u.1 = v.1 then w u.1 * |u.2.1 - v.2.1| else w u.1 * u.2.1 + w v.1 * v.2.1

private noncomputable def broomDist (u v : Broom) : ℝ :=
  starDist broomWeight (broomRep u) (broomRep v)

private theorem broomRep_pair_of_ne_zero {n : ℕ} {t : unitInterval} (ht : t.1 ≠ 0) :
    broomRep (broomPt n t) = (n, t) := by
  exact Prod.ext (broomPt_index_of_ne_zero ht) (broomPt_param_of_ne_zero ht)

private theorem broomPt_zero (n : ℕ) : broomPt n 0 = broomPt 0 0 := by
  apply Subtype.ext
  simp [broomPt, broomArm, plane]

private theorem broomRep_param_zero (n : ℕ) : (broomRep (broomPt n 0)).2 = 0 := by
  have h := broomRep_spec (broomPt n 0)
  have h0 := congrArg (fun p : Broom ↦ p.val 0) h
  have h0' : (broomRep (broomPt n 0)).2.1 * radius (broomRep (broomPt n 0)).1 = 0 := by
    simpa only [broomPt, broomArm, plane_apply_zero, Set.Icc.coe_zero,
      zero_mul] using h0
  apply Subtype.ext
  exact (mul_eq_zero.mp h0').resolve_right (radius_pos _).ne'

private theorem starDist_zero_left (w : ℕ → ℝ) (n m : ℕ) (s : unitInterval) :
    starDist w (n, 0) (m, s) = w m * s.1 := by
  rw [starDist]
  split_ifs with h
  · cases h
    simp [abs_of_nonneg (unitInterval.nonneg s)]
  · simp

private theorem starDist_zero_right (w : ℕ → ℝ) (n m : ℕ) (t : unitInterval) :
    starDist w (n, t) (m, 0) = w n * t.1 := by
  rw [starDist]
  split_ifs with h
  · cases h
    simp [abs_of_nonneg (unitInterval.nonneg t)]
  · simp

private theorem broomDist_zero_left (n m : ℕ) (s : unitInterval) :
    broomDist (broomPt n 0) (broomPt m s) = broomWeight m * s.1 := by
  by_cases hs : s.1 = 0
  · have hs0 : s = 0 := Subtype.ext hs
    subst s
    rw [broomDist, starDist, broomRep_param_zero, broomRep_param_zero]
    norm_num
  · rw [broomDist, broomRep_pair_of_ne_zero hs]
    generalize hz : broomRep (broomPt n 0) = z
    obtain ⟨k, z⟩ := z
    have hz0 : z = 0 := by
      have h := broomRep_param_zero n
      rw [hz] at h
      exact h
    subst z
    exact starDist_zero_left _ _ _ _

private theorem broomDist_zero_right (n m : ℕ) (t : unitInterval) :
    broomDist (broomPt n t) (broomPt m 0) = broomWeight n * t.1 := by
  by_cases ht : t.1 = 0
  · have ht0 : t = 0 := Subtype.ext ht
    subst t
    rw [broomDist, starDist, broomRep_param_zero, broomRep_param_zero]
    simp
  · rw [broomDist, broomRep_pair_of_ne_zero ht]
    generalize hz : broomRep (broomPt m 0) = z
    obtain ⟨k, z⟩ := z
    have hz0 : z = 0 := by
      have h := broomRep_param_zero m
      rw [hz] at h
      exact h
    subst z
    exact starDist_zero_right _ _ _ _

private theorem broomDist_arm (n m : ℕ) (t s : unitInterval) :
    broomDist (broomPt n t) (broomPt m s) = starDist broomWeight (n, t) (m, s) := by
  by_cases ht : t.1 = 0
  · have ht0 : t = 0 := Subtype.ext ht
    subst t
    rw [broomDist_zero_left, starDist_zero_left]
  · have htrep := broomRep_pair_of_ne_zero (n := n) (t := t) ht
    by_cases hs : s.1 = 0
    · have hs0 : s = 0 := Subtype.ext hs
      subst s
      rw [broomDist_zero_right, starDist_zero_right]
    · have hsrep := broomRep_pair_of_ne_zero (n := m) (t := s) hs
      rw [broomDist, htrep, hsrep]

private theorem starDist_self (w : ℕ → ℝ) (u : ℕ × unitInterval) : starDist w u u = 0 := by
  simp [starDist]

private theorem starDist_comm (w : ℕ → ℝ) (u v : ℕ × unitInterval) :
    starDist w u v = starDist w v u := by
  by_cases h : u.1 = v.1
  · simp [starDist, h, abs_sub_comm]
  · simp [starDist, h, Ne.symm h, add_comm]

private noncomputable def starRadial (w : ℕ → ℝ) (u : ℕ × unitInterval) : ℝ :=
  w u.1 * u.2.1

private noncomputable def starCommon (w : ℕ → ℝ) (u v : ℕ × unitInterval) : ℝ :=
  if u.1 = v.1 then min (starRadial w u) (starRadial w v) else 0

private theorem starRadial_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (u : ℕ × unitInterval) : 0 ≤ starRadial w u :=
  mul_nonneg (hw u.1) u.2.2.1

private theorem starCommon_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (u v : ℕ × unitInterval) : 0 ≤ starCommon w u v := by
  rw [starCommon]
  split_ifs
  · exact le_min (starRadial_nonneg w hw u) (starRadial_nonneg w hw v)
  · exact le_rfl

private theorem starCommon_le_left (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (u v : ℕ × unitInterval) : starCommon w u v ≤ starRadial w u := by
  rw [starCommon]
  split_ifs
  · exact min_le_left _ _
  · exact starRadial_nonneg w hw u

private theorem starCommon_le_right (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (u v : ℕ × unitInterval) : starCommon w u v ≤ starRadial w v := by
  rw [starCommon]
  split_ifs
  · exact min_le_right _ _
  · exact starRadial_nonneg w hw v

private theorem starDist_eq (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (u v : ℕ × unitInterval) :
    starDist w u v = starRadial w u + starRadial w v - 2 * starCommon w u v := by
  rw [starDist, starCommon]
  split_ifs with h
  · have habs : w u.1 * |u.2.1 - v.2.1| = |starRadial w u - starRadial w v| := by
      simp only [starRadial]
      rw [← h, ← abs_of_nonneg (hw u.1), ← abs_mul, mul_sub]
      simp only [abs_of_nonneg (hw u.1)]
    rw [habs]
    rcases le_total (starRadial w u) (starRadial w v) with huv | hvu
    · rw [min_eq_left huv, abs_of_nonpos (sub_nonpos.mpr huv)]
      ring
    · rw [min_eq_right hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
      ring
  · simp [starRadial]

private theorem starCommon_comm (w : ℕ → ℝ) (u v : ℕ × unitInterval) :
    starCommon w u v = starCommon w v u := by
  by_cases h : u.1 = v.1
  · simp [starCommon, h, min_comm]
  · simp [starCommon, h, Ne.symm h]

theorem radial_min_trans (A B C : ℝ) :
    min (min A B) (min B C) ≤ min A C := by
  exact le_min
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))

private theorem starCommon_overlap (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (a b c : ℕ × unitInterval) :
    min (starCommon w a b) (starCommon w b c) ≤ starCommon w a c := by
  by_cases hab : a.1 = b.1
  · by_cases hbc : b.1 = c.1
    · have hac : a.1 = c.1 := hab.trans hbc
      simp only [starCommon, hab, hbc, ↓reduceIte]
      exact radial_min_trans _ _ _
    · have hzero : min (starCommon w a b) (starCommon w b c) = 0 := by
        simp only [starCommon, hbc, ↓reduceIte]
        exact min_eq_right (starCommon_nonneg w hw a b)
      rw [hzero]
      exact starCommon_nonneg w hw a c
  · have hzero : min (starCommon w a b) (starCommon w b c) = 0 := by
      simp only [starCommon, hab, ↓reduceIte]
      exact min_eq_left (starCommon_nonneg w hw b c)
    rw [hzero]
    exact starCommon_nonneg w hw a c

private theorem pair_min_le_of_le {A B C D E F : ℝ} (hab : A ≤ B)
    (h₁ : min C F ≤ A) (h₂ : min E D ≤ A)
    (h₃ : min C E ≤ B) (h₄ : min F D ≤ B) :
    min (C + D) (E + F) ≤ A + B := by
  rcases min_le_iff.mp h₁ with hc | hf
  · by_cases hd : D ≤ B
    · apply (min_le_left _ _).trans
      nlinarith
    · have he : E ≤ A := (min_le_iff.mp h₂).resolve_right (by linarith)
      have hf : F ≤ B := (min_le_iff.mp h₄).resolve_right hd
      apply (min_le_right _ _).trans
      linarith
  · by_cases he : E ≤ B
    · apply (min_le_right _ _).trans
      linarith
    · have hd : D ≤ A := (min_le_iff.mp h₂).resolve_left (by linarith)
      have hc : C ≤ B := (min_le_iff.mp h₃).resolve_right he
      apply (min_le_left _ _).trans
      linarith

theorem pair_min_le {A B C D E F : ℝ}
    (h₁ : min C F ≤ A) (h₂ : min E D ≤ A)
    (h₃ : min C E ≤ B) (h₄ : min F D ≤ B) :
    min (C + D) (E + F) ≤ A + B := by
  rcases le_total A B with h | h
  · exact pair_min_le_of_le h h₁ h₂ h₃ h₄
  · have hh := pair_min_le_of_le (A := B) (B := A) (C := C) (D := D)
      (E := F) (F := E) h h₃ h₄ h₁ h₂
    simpa only [add_comm] using hh

private theorem starDist_triangle (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (a b c : ℕ × unitInterval) :
    starDist w a c ≤ starDist w a b + starDist w b c := by
  have ho := starCommon_overlap w hw a b c
  have h₁ := starCommon_le_left w hw b c
  have h₂ := starCommon_le_right w hw a b
  rw [starDist_eq w hw, starDist_eq w hw, starDist_eq w hw]
  rcases min_le_iff.mp ho with h | h <;> linarith

private theorem starDist_fourPoint (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (a b c d : ℕ × unitInterval) :
    starDist w a b + starDist w c d ≤
      max (starDist w a c + starDist w b d) (starDist w a d + starDist w b c) := by
  have ho : min (starCommon w a c + starCommon w b d)
      (starCommon w a d + starCommon w b c) ≤
      starCommon w a b + starCommon w c d := by
    apply pair_min_le
    · simpa only [starCommon_comm] using starCommon_overlap w hw a c b
    · simpa only [starCommon_comm] using starCommon_overlap w hw a d b
    · simpa only [starCommon_comm] using starCommon_overlap w hw c a d
    · simpa only [starCommon_comm] using starCommon_overlap w hw c b d
  rw [starDist_eq w hw, starDist_eq w hw, starDist_eq w hw,
    starDist_eq w hw, starDist_eq w hw, starDist_eq w hw]
  apply le_max_iff.mpr
  rcases min_le_iff.mp ho with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem broomDist_triangle (u v w : Broom) :
    broomDist u w ≤ broomDist u v + broomDist v w :=
  starDist_triangle broomWeight (fun n ↦ (broomWeight_pos n).le) _ _ _

private theorem broom_fourPoint_raw (u v w z : Broom) :
    broomDist u v + broomDist w z ≤
      max (broomDist u w + broomDist v z) (broomDist u z + broomDist v w) :=
  starDist_fourPoint broomWeight (fun n ↦ (broomWeight_pos n).le) _ _ _ _

private theorem broomDist_self (u : Broom) : broomDist u u = 0 := starDist_self _ _

private theorem broomDist_comm (u v : Broom) : broomDist u v = broomDist v u :=
  starDist_comm _ _ _

private theorem broomDist_nonneg (u v : Broom) : 0 ≤ broomDist u v := by
  rw [broomDist, starDist]
  split_ifs
  · exact mul_nonneg (broomWeight_pos _).le (abs_nonneg _)
  · exact add_nonneg (mul_nonneg (broomWeight_pos _).le (broomRep u).2.2.1)
      (mul_nonneg (broomWeight_pos _).le (broomRep v).2.2.1)

private theorem broomDist_eq_zero (u v : Broom) (h : broomDist u v = 0) : u = v := by
  rw [broomDist, starDist] at h
  split_ifs at h with hidx
  · have ht : (broomRep u).2 = (broomRep v).2 := by
      apply Subtype.ext
      have hz : |(broomRep u).2.1 - (broomRep v).2.1| = 0 := by
        exact (mul_eq_zero.mp h).resolve_left (broomWeight_pos _).ne'
      exact sub_eq_zero.mp (abs_eq_zero.mp hz)
    rw [← broomRep_spec u, ← broomRep_spec v, hidx, ht]
  · have hu0 : (broomRep u).2.1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (broomWeight_pos (broomRep u).1).ne'
      have hr : 0 ≤ broomWeight (broomRep v).1 * (broomRep v).2.1 :=
        mul_nonneg (broomWeight_pos _).le (broomRep v).2.2.1
      have hl : 0 ≤ broomWeight (broomRep u).1 * (broomRep u).2.1 :=
        mul_nonneg (broomWeight_pos _).le (broomRep u).2.2.1
      linarith
    have hv0 : (broomRep v).2.1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (broomWeight_pos (broomRep v).1).ne'
      have hr : 0 ≤ broomWeight (broomRep u).1 * (broomRep u).2.1 :=
        mul_nonneg (broomWeight_pos _).le (broomRep u).2.2.1
      have hl : 0 ≤ broomWeight (broomRep v).1 * (broomRep v).2.1 :=
        mul_nonneg (broomWeight_pos _).le (broomRep v).2.2.1
      linarith
    rw [← broomRep_spec u, ← broomRep_spec v]
    have hu : (broomRep u).2 = 0 := Subtype.ext hu0
    have hv : (broomRep v).2 = 0 := Subtype.ext hv0
    rw [hu, hv]
    apply Subtype.ext
    simp [broomPt, broomArm, plane]

private theorem broom_plane_same_dist (n : ℕ) (t s : unitInterval) :
    dist (broomArm n t) (broomArm n s) = broomWeight n * |t.1 - s.1| := by
  rw [PiLp.dist_eq_of_L2]
  simp only [Fin.sum_univ_two, broomArm, plane_apply_zero, plane_apply_one,
    Real.dist_eq, sq_abs]
  have hid : (t.1 * radius n - s.1 * radius n) ^ 2 +
      (t.1 * radius n ^ 2 - s.1 * radius n ^ 2) ^ 2 =
      (t.1 - s.1) ^ 2 * (radius n ^ 2 + radius n ^ 4) := by ring
  rw [hid, Real.sqrt_mul (sq_nonneg (t.1 - s.1)), Real.sqrt_sq_eq_abs]
  rw [broomWeight, mul_comm]

private theorem broom_plane_origin (n : ℕ) (t : unitInterval) :
    dist (broomArm n t) (plane 0 0) = broomWeight n * t.1 := by
  have h := broom_plane_same_dist n t 0
  simpa [broomArm, plane, abs_of_nonneg t.2.1] using h

private theorem broom_plane_le (u v : Broom) : dist u.1 v.1 ≤ broomDist u v := by
  obtain ⟨⟨n, t⟩, rfl⟩ := broom_exists_repr u
  obtain ⟨⟨m, r⟩, rfl⟩ := broom_exists_repr v
  change dist (broomArm n t) (broomArm m r) ≤ broomDist (broomPt n t) (broomPt m r)
  rw [broomDist_arm]
  by_cases h : n = m
  · subst m
    simp [starDist, broom_plane_same_dist]
  · simpa [starDist, h, broom_plane_origin, dist_comm (plane 0 0)] using
      dist_triangle (broomArm n t) (plane 0 0) (broomArm m r)

private theorem broomDist_continuousAt_pt (n : ℕ) (t : unitInterval) :
    ContinuousAt (fun y : Broom ↦ broomDist y (broomPt n t)) (broomPt n t) := by
  by_cases ht : t.1 = 0
  · have ht0 : t = 0 := Subtype.ext ht
    subst t
    have he (y : Broom) : broomDist y (broomPt n 0) = dist y.1 (plane 0 0) := by
      rw [← broomRep_spec y, broomDist_zero_right]
      exact (broom_plane_origin _ _).symm
    simp only [he]
    exact (continuous_subtype_val.dist continuous_const).continuousAt
  obtain ⟨δ₀, hδ₀, hindex⟩ := broomArm_index_near ht
  apply Metric.continuousAt_iff.2
  intro ε hε
  refine ⟨min δ₀ ε, lt_min hδ₀ hε, fun y hy ↦ ?_⟩
  have he : broomPt (broomRep y).1 (broomRep y).2 = y := broomRep_spec y
  have hplane : dist (broomArm (broomRep y).1 (broomRep y).2) (broomArm n t) < ε := by
    rw [← he] at hy
    exact hy.trans_le (min_le_right _ _)
  have hindex₀ : (broomRep y).1 = n := by
    have hy0 := hy
    rw [← he] at hy0
    exact (hindex _ _ (hy0.trans_le (min_le_left _ _))).1
  simp only [Real.dist_eq, broomDist_self, sub_zero, abs_of_nonneg (broomDist_nonneg _ _)]
  rw [← he, broomDist_arm]
  simpa [hindex₀, starDist, broom_plane_same_dist] using hplane

private theorem broom_dist_open (s : Set Broom) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, broomDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs x hx
    refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
    exact Metric.mem_ball.2 (by rw [dist_comm]; exact (broom_plane_le x y).trans_lt hy)
  · intro hs
    apply Metric.isOpen_iff.2
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.1 (broomDist_continuousAt_pt
      (broomRep x).1 (broomRep x).2) ε hε
    have he : broomPt (broomRep x).1 (broomRep x).2 = x := broomRep_spec x
    rw [he] at hlocal
    refine ⟨δ, hδ, fun y hy ↦ hball y ?_⟩
    rw [broomDist_comm]
    have hh := hlocal hy
    simpa only [Real.dist_eq, broomDist_self, sub_zero,
      abs_of_nonneg (broomDist_nonneg _ _)] using hh

@[instance_reducible] private noncomputable def broomIntrinsicMetric : MetricSpace Broom where
  __ := MetricSpace.ofDistTopology broomDist broomDist_self broomDist_comm broomDist_triangle
    broom_dist_open (fun u v h ↦ broomDist_eq_zero u v h)

private theorem broomCompact :
    @CompactSpace Broom broomIntrinsicMetric.toUniformSpace.toTopologicalSpace :=
  ⟨isCompact_iff_isCompact_univ.1 isCompact_broomSet⟩

private theorem broom_fourPoint : @FourPoint Broom broomIntrinsicMetric := by
  intro u v w z
  change broomDist u v + broomDist w z ≤
    max (broomDist u w + broomDist v z) (broomDist u z + broomDist v w)
  exact broom_fourPoint_raw u v w z

private theorem broomDist_same (n : ℕ) (t s : unitInterval) :
    broomDist (broomPt n t) (broomPt n s) = broomWeight n * |t.1 - s.1| := by
  rw [broomDist_arm]
  simp [starDist]

private theorem broomDist_diff {n m : ℕ} (h : n ≠ m) (t s : unitInterval) :
    broomDist (broomPt n t) (broomPt m s) = broomWeight n * t.1 + broomWeight m * s.1 := by
  rw [broomDist_arm]
  simp [starDist, h]

private theorem broom_mid_same (n : ℕ) (t s : unitInterval) :
    ∃ q, broomDist (broomPt n t) (broomPt n q) =
        broomDist (broomPt n t) (broomPt n s) / 2 ∧
      broomDist (broomPt n q) (broomPt n s) =
        broomDist (broomPt n t) (broomPt n s) / 2 := by
  let q : unitInterval := ⟨(t.1 + s.1) / 2, by
    constructor <;> nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩
  have h₁ : |t.1 - q.1| = |t.1 - s.1| / 2 := by
    change |t.1 - (t.1 + s.1) / 2| = _
    rw [show t.1 - (t.1 + s.1) / 2 = (t.1 - s.1) / 2 by ring, abs_div]
    norm_num
  have h₂ : |q.1 - s.1| = |t.1 - s.1| / 2 := by
    change |(t.1 + s.1) / 2 - s.1| = _
    rw [show (t.1 + s.1) / 2 - s.1 = (t.1 - s.1) / 2 by ring, abs_div]
    norm_num
  refine ⟨q, ?_, ?_⟩
  · simp only [broomDist_same, h₁]; ring
  · simp only [broomDist_same, h₂]; ring

private theorem broom_mid_diff {n m : ℕ} (hnm : n ≠ m) (t s : unitInterval) :
    ∃ q : Broom, broomDist (broomPt n t) q =
        broomDist (broomPt n t) (broomPt m s) / 2 ∧
      broomDist q (broomPt m s) = broomDist (broomPt n t) (broomPt m s) / 2 := by
  have hn := broomWeight_pos n
  have hm := broomWeight_pos m
  by_cases h : broomWeight n * t.1 ≤ broomWeight m * s.1
  · let r : ℝ := (broomWeight m * s.1 - broomWeight n * t.1) / (2 * broomWeight m)
    have hrs : r ≤ s.1 := by
      dsimp [r]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hn.le t.2.1]
    let q : unitInterval := ⟨r, div_nonneg (sub_nonneg.2 h) (by positivity),
      hrs.trans s.2.2⟩
    refine ⟨broomPt m q, ?_, ?_⟩
    · simp only [broomDist_diff hnm]
      dsimp [q, r]
      field_simp [hn.ne', hm.ne']
      ring
    · simp only [broomDist_same, broomDist_diff hnm]
      rw [abs_of_nonpos (sub_nonpos.2 hrs)]
      dsimp [q, r]
      field_simp [hn.ne', hm.ne']
      ring
  · have h' : broomWeight m * s.1 ≤ broomWeight n * t.1 := le_of_not_ge h
    let r : ℝ := (broomWeight n * t.1 - broomWeight m * s.1) / (2 * broomWeight n)
    have hrt : r ≤ t.1 := by
      dsimp [r]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hm.le s.2.1]
    let q : unitInterval := ⟨r, div_nonneg (sub_nonneg.2 h') (by positivity),
      hrt.trans t.2.2⟩
    refine ⟨broomPt n q, ?_, ?_⟩
    · simp only [broomDist_same, broomDist_diff hnm]
      rw [abs_of_nonneg (sub_nonneg.2 hrt)]
      dsimp [q, r]
      field_simp [hn.ne', hm.ne']
      ring
    · simp only [broomDist_diff hnm]
      dsimp [q, r]
      field_simp [hn.ne', hm.ne']
      ring

private theorem broom_hseg :
    ∀ u v : Broom, ∃ γ, @IsSegment Broom broomIntrinsicMetric u v γ := by
  intro u v
  have hmid : @HasMidpoints Broom broomIntrinsicMetric := by
    intro a b
    change ∃ q, broomDist a q = broomDist a b / 2 ∧ broomDist q b = broomDist a b / 2
    rw [← broomRep_spec a, ← broomRep_spec b]
    by_cases h : (broomRep a).1 = (broomRep b).1
    · obtain ⟨q, hq⟩ := broom_mid_same (broomRep a).1 (broomRep a).2 (broomRep b).2
      exact ⟨broomPt (broomRep a).1 q, by simpa [h] using hq⟩
    · exact broom_mid_diff h (broomRep a).2 (broomRep b).2
  let : MetricSpace Broom := broomIntrinsicMetric
  let : CompactSpace Broom := broomCompact
  exact exists_isSegment hmid u v
local notation "bsegment" => @segment Broom broomIntrinsicMetric
private theorem broom_segment_eq_union_of_mem {u p v : Broom}
    (hp : p ∈ bsegment u v) : bsegment u v = bsegment u p ∪ bsegment p v := by
  let : MetricSpace Broom := broomIntrinsicMetric; obtain ⟨γ, hγ⟩ := broom_hseg u v
  have hmem := hp; rw [segment_eq_image broom_fourPoint hγ] at hp
  obtain ⟨t, ht, hpt⟩ := hp; ext c; constructor
  · intro hc; rw [segment_eq_image broom_fourPoint hγ] at hc
    obtain ⟨s, hs, rfl⟩ := hc; rcases le_total s t with hst | hst
    · apply Or.inl; rw [mem_segment_iff, ← hpt, hγ.dist_left hs, hγ.dist_left ht,
        hγ.2.2 s hs t ht, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
    · apply Or.inr; rw [mem_segment_iff, ← hpt, hγ.2.2 t ht s hs, hγ.dist_right hs,
        hγ.dist_right ht, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
  · rw [mem_segment_iff] at hmem
    change broomDist u p + broomDist p v = broomDist u v at hmem
    intro hc; rcases hc with hc | hc
    · rw [mem_segment_iff] at hc ⊢
      change broomDist u c + broomDist c p = broomDist u p at hc
      change broomDist u c + broomDist c v = broomDist u v
      have htriangle := broomDist_triangle c p v
      linarith [broomDist_triangle u c v]
    · rw [mem_segment_iff] at hc ⊢
      change broomDist p c + broomDist c v = broomDist p v at hc
      change broomDist u c + broomDist c v = broomDist u v
      have htriangle := broomDist_triangle u p c
      linarith [broomDist_triangle u c v]
private theorem broom_segment_eq_arms {n m : ℕ} (hnm : n ≠ m) (t s : unitInterval) :
    bsegment (broomPt n t) (broomPt m s) =
      bsegment (broomPt n t) (broomPt 0 0) ∪ bsegment (broomPt 0 0) (broomPt m s) := by
  let : MetricSpace Broom := broomIntrinsicMetric
  have hp : broomPt n 0 ∈ bsegment (broomPt n t) (broomPt m s) := by
    rw [mem_segment_iff]
    change broomDist (broomPt n t) (broomPt n 0) +
      broomDist (broomPt n 0) (broomPt m s) = broomDist (broomPt n t) (broomPt m s)
    rw [broomDist_zero_right, broomDist_zero_left, broomDist_diff hnm]
  rw [broom_segment_eq_union_of_mem hp, broomPt_zero n]
private theorem broom_image_eq_arms {n m : ℕ} (hnm : n ≠ m) (t s : unitInterval) :
    ∃ γ, @IsSegment Broom broomIntrinsicMetric (broomPt n t) (broomPt m s) γ ∧
      γ '' Icc 0 (@dist Broom broomIntrinsicMetric.toDist (broomPt n t) (broomPt m s)) =
        bsegment (broomPt n t) (broomPt 0 0) ∪ bsegment (broomPt 0 0) (broomPt m s) := by
  let : MetricSpace Broom := broomIntrinsicMetric
  obtain ⟨γ, hγ⟩ := broom_hseg (broomPt n t) (broomPt m s)
  exact ⟨γ, hγ,
    (segment_eq_image broom_fourPoint hγ).symm.trans (broom_segment_eq_arms hnm t s)⟩
private theorem starCommon_lt_tip (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    {a : ℕ × unitInterval} {n : ℕ} (ha : a ≠ (n, 1)) :
    starCommon w a (n, 1) < starRadial w (n, 1) := by
  by_cases h : a.1 = n
  · simp only [starCommon, h, ite_true]
    have hle : starRadial w a ≤ starRadial w (n, 1) := by
      simpa only [starRadial, h] using
        mul_le_mul_of_nonneg_left (by simpa [h] using a.2.2.2) (hw n).le
    rw [min_eq_left hle]
    refine lt_of_le_of_ne hle fun heq ↦ ha ?_
    apply Prod.ext h
    apply Subtype.ext
    have ha' : w n * a.2.1 = w n * 1 := by simpa [starRadial, h] using heq
    exact mul_left_cancel₀ (hw n).ne' ha'
  · simp [starCommon, h, starRadial, hw n]

private theorem star_mem_segment_tip (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    {a b : ℕ × unitInterval} {n : ℕ}
    (h : starDist w a (n, 1) + starDist w (n, 1) b = starDist w a b) :
    a = (n, 1) ∨ b = (n, 1) := by
  by_cases ha : a = (n, 1)
  · exact Or.inl ha
  by_cases hb : b = (n, 1)
  · exact Or.inr hb
  exfalso
  have ha' := starCommon_lt_tip w hw ha
  have hb' := starCommon_lt_tip w hw hb
  rw [starCommon_comm w b (n, 1)] at hb'
  have hover := starCommon_overlap w (fun k ↦ (hw k).le) a (n, 1) b
  rw [starDist_eq w (fun k ↦ (hw k).le), starDist_eq w (fun k ↦ (hw k).le),
    starDist_eq w (fun k ↦ (hw k).le)] at h
  rcases le_total (starCommon w a (n, 1)) (starCommon w (n, 1) b) with hab | hba
  · rw [min_eq_left hab] at hover
    linarith
  · rw [min_eq_right hba] at hover
    linarith

private theorem broom_tip_leaf (n : ℕ) :
    @IsLeaf Broom broomIntrinsicMetric (broomPt n 1) := by
  intro a b hab
  change broomDist a (broomPt n 1) + broomDist (broomPt n 1) b = broomDist a b at hab
  rw [← broomRep_spec a, ← broomRep_spec b] at hab ⊢
  simp only [broomDist_arm] at hab
  rcases star_mem_segment_tip broomWeight broomWeight_pos hab with h | h
  · exact Or.inl (congrArg (fun z : ℕ × unitInterval ↦ broomPt z.1 z.2) h.symm)
  · exact Or.inr (congrArg (fun z : ℕ × unitInterval ↦ broomPt z.1 z.2) h.symm)

private theorem broomRep_ne_zero {u : Broom} (hu : u ≠ broomPt 0 0) :
    (broomRep u).2.1 ≠ 0 := by
  intro h
  apply hu
  rw [← broomRep_spec u, show (broomRep u).2 = 0 from Subtype.ext h, broomPt_zero]

private def broomOpenArm (n : ℕ) : Set Broom :=
  {u | (broomRep u).1 = n ∧ (broomRep u).2.1 ≠ 0}

private theorem broomPt_mem_openArm {n : ℕ} {t : unitInterval} (ht : t.1 ≠ 0) :
    broomPt n t ∈ broomOpenArm n :=
  ⟨broomPt_index_of_ne_zero ht, by rw [broomPt_param_of_ne_zero ht]; exact ht⟩

private theorem isOpen_broomOpenArm (n : ℕ) :
    @IsOpen Broom broomIntrinsicMetric.toUniformSpace.toTopologicalSpace (broomOpenArm n) := by
  rw [@Metric.isOpen_iff Broom broomIntrinsicMetric.toPseudoMetricSpace]
  intro u hu
  obtain ⟨δ, hδ, hsep⟩ := broomArm_index_near (n := n) hu.2
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  change broomDist v u < δ at hv
  have hd : dist (broomArm (broomRep v).1 (broomRep v).2)
      (broomArm (broomRep u).1 (broomRep u).2) < δ := by
    calc
      _ = dist (broomPt (broomRep v).1 (broomRep v).2).1
          (broomPt (broomRep u).1 (broomRep u).2).1 := rfl
      _ = dist v.1 u.1 := by rw [broomRep_spec, broomRep_spec]
      _ ≤ broomDist v u := broom_plane_le v u
      _ < δ := hv
  rw [hu.1] at hd
  exact hsep _ _ hd

private theorem broom_degree_origin :
    @degree Broom broomIntrinsicMetric (broomPt 0 0) = ⊤ := by
  let P := ↥(({broomPt 0 0} : Set Broom)ᶜ)
  let tip : ℕ → P := fun n ↦ ⟨broomPt n 1, by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have hc := congrArg (fun u : Broom ↦ u.1 0) h
    have hz : radius n = 0 := by simpa [broomPt, broomArm] using hc
    exact (radius_pos n).ne' hz⟩
  have htip_mem (n : ℕ) : (tip n : Broom) ∈ broomOpenArm n := by
    exact broomPt_mem_openArm one_ne_zero
  have hclopen (n : ℕ) : IsClopen (Subtype.val ⁻¹' broomOpenArm n : Set P) := by
    refine ⟨?_, (isOpen_broomOpenArm n).preimage continuous_subtype_val⟩
    rw [← isOpen_compl_iff]
    have heq : (Subtype.val ⁻¹' broomOpenArm n : Set P)ᶜ =
        ⋃ m : {m : ℕ // m ≠ n}, Subtype.val ⁻¹' broomOpenArm m.1 := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_preimage, broomOpenArm, Set.mem_ofPred_eq,
        Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hu
        have hz : (broomRep u.1).2.1 ≠ 0 := broomRep_ne_zero u.2
        exact ⟨(broomRep u.1).1, fun h ↦ hu ⟨h, hz⟩, ⟨rfl, hz⟩⟩
      · rintro ⟨m, hmn, hm⟩
        exact fun hu ↦ hmn (hm.1.symm.trans hu.1)
    rw [heq]
    exact isOpen_iUnion fun m ↦ (isOpen_broomOpenArm m.1).preimage continuous_subtype_val
  have hcomp : Function.Injective (fun n ↦ ConnectedComponents.mk (tip n)) := by
    intro n m h
    rw [ConnectedComponents.coe_eq_coe] at h
    have hm : tip m ∈ connectedComponent (tip n) := by
      rw [h]
      exact mem_connectedComponent
    have hm' := (hclopen n).connectedComponent_subset (htip_mem n) hm
    exact ((broomPt_index_of_ne_zero (n := m) (t := 1) one_ne_zero).symm.trans hm'.1).symm
  let _ : Infinite (ConnectedComponents P) := Infinite.of_injective _ hcomp
  change ENat.card (ConnectedComponents P) = ⊤
  exact ENat.card_eq_top_of_infinite

private theorem broom_nontrivial : Nontrivial Broom := by
  refine ⟨⟨broomPt 0 1, broomPt 1 1, fun h ↦ ?_⟩⟩
  have hi := congrArg (fun u : Broom ↦ (broomRep u).1) h
  rw [broomPt_index_of_ne_zero one_ne_zero, broomPt_index_of_ne_zero one_ne_zero] at hi
  exact zero_ne_one hi

private theorem broom_tip_degree (n : ℕ) :
    @degree Broom broomIntrinsicMetric (broomPt n 1) = 1 :=
  (@isLeaf_iff_degree_eq_one Broom broomIntrinsicMetric broom_nontrivial
    broom_fourPoint broom_hseg (broomPt n 1)).1 (broom_tip_leaf n)

private theorem broom_not_binary : ¬ @IsBinary Broom broomIntrinsicMetric := by
  intro h
  have hd := h (broomPt 0 0)
  rw [broom_degree_origin] at hd
  simp at hd

private noncomputable def broomLabels : ℕ → Broom := fun n ↦ broomPt n 1

private theorem broom_labels_spec :
    Function.Injective broomLabels ∧
      ∀ n, @degree Broom broomIntrinsicMetric (broomLabels n) = 1 := by
  constructor
  · intro n m h
    change broomPt n 1 = broomPt m 1 at h
    have hi := congrArg (fun u : Broom ↦ (broomRep u).1) h
    rw [broomPt_index_of_ne_zero (n := n) (t := 1) (by norm_num),
      broomPt_index_of_ne_zero (n := m) (t := 1) (by norm_num)] at hi
    exact hi
  · exact broom_tip_degree

private theorem broom_first_pair :
    IdentificationQuotient.IsPrescribedPair (gluLeft broomLabels (⊤ : ℕ∞))
      (@gluRight Broom broomIntrinsicMetric broom_fourPoint broom_hseg broomLabels (⊤ : ℕ∞))
      (broomLabels 1) (broomLabels 0) :=
  ⟨⟨0, by simp⟩, Or.inl ⟨rfl, (@attachmentPoint_zero Broom broomIntrinsicMetric
    broom_fourPoint broom_hseg broomLabels).symm⟩⟩

private theorem broom_attachment_origin (i : ℕ) (hi : 1 ≤ i) :
    @attachmentPoint Broom broomIntrinsicMetric broom_fourPoint broom_hseg broomLabels i =
      broomPt 0 0 := by
  unfold attachmentPoint
  symm
  apply @eq_spanProjection Broom broomIntrinsicMetric i broom_fourPoint broom_hseg
  · simp only [span, Set.mem_iUnion]
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    change broomDist (broomPt 0 1) (broomPt 0 0) +
      broomDist (broomPt 0 0) (broomPt 1 1) = broomDist (broomPt 0 1) (broomPt 1 1)
    rw [broomDist_zero_right, broomDist_zero_left, broomDist_diff zero_ne_one]
  · intro q hq
    change broomDist (broomLabels (i + 1)) (broomPt 0 0) ≤
      broomDist (broomLabels (i + 1)) q
    rw [broomLabels, broomDist_zero_right, ← broomRep_spec q, broomDist_arm,
      starDist_eq broomWeight (fun n ↦ (broomWeight_pos n).le)]
    have hzero (hidx : (broomRep q).1 = i + 1) : (broomRep q).2.1 = 0 := by
      simp only [span, Set.mem_iUnion] at hq
      obtain ⟨a, b, hab⟩ := hq
      have ha : a.1 ≠ (broomRep q).1 := by omega
      have hb : (broomRep q).1 ≠ b.1 := by omega
      change broomDist (broomPt a.1 1) q + broomDist q (broomPt b.1 1) =
        broomDist (broomPt a.1 1) (broomPt b.1 1) at hab
      rw [← broomRep_spec q] at hab
      simp only [broomDist_arm, starDist_eq broomWeight
        (fun n ↦ (broomWeight_pos n).le), starCommon, ha, hb, ite_false] at hab
      have hc := starCommon_nonneg broomWeight (fun n ↦ (broomWeight_pos n).le)
        (a.1, 1) (b.1, 1)
      have hqr : 0 ≤ starRadial broomWeight (broomRep q) :=
        starRadial_nonneg _ (fun n ↦ (broomWeight_pos n).le) _
      have hz : starRadial broomWeight (broomRep q) = 0 := by
        change 0 ≤ (if a.1 = b.1 then _ else _) at hc
        linarith
      exact (mul_eq_zero.mp hz).resolve_left (broomWeight_pos _).ne'
    have hcommon : starCommon broomWeight (i + 1, 1) (broomRep q) = 0 := by
      rw [starCommon]
      split_ifs with hidx
      · simp [starRadial, hzero hidx.symm, (broomWeight_pos _).le]
      · rfl
    rw [hcommon]
    have hr := starRadial_nonneg broomWeight (fun n ↦ (broomWeight_pos n).le) (broomRep q)
    norm_num [starRadial] at hr ⊢
    linarith

private theorem broom_counterexample :
    let x := broomLabels
    Relation.EqvGen
        (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
          (@gluRight Broom broomIntrinsicMetric broom_fourPoint broom_hseg x
            (⊤ : ℕ∞))) (x 2) (x 3) ∧
      ¬ (x 2 = x 3 ∨ ∃ i : GluIndex (⊤ : ℕ∞),
        (x 2 = x (i.1 + 1) ∧
          x 3 = @attachmentPoint Broom broomIntrinsicMetric
            broom_fourPoint broom_hseg x i.1) ∨
        (x 2 = @attachmentPoint Broom broomIntrinsicMetric
            broom_fourPoint broom_hseg x i.1 ∧
          x 3 = x (i.1 + 1))) := by
  dsimp only
  have hne (n : ℕ) : broomLabels n ≠ broomPt 0 0 := by
    intro h
    have hc := congrArg (fun u : Broom ↦ u.1 0) h
    have hz : radius n = 0 := by simpa [broomLabels, broomPt, broomArm] using hc
    exact (radius_pos n).ne' hz
  constructor
  · have h₁ : IdentificationQuotient.IsPrescribedPair
        (gluLeft broomLabels (⊤ : ℕ∞))
        (@gluRight Broom broomIntrinsicMetric broom_fourPoint broom_hseg broomLabels (⊤ : ℕ∞))
        (broomLabels 2) (broomPt 0 0) :=
      ⟨⟨1, by simp⟩, Or.inl ⟨rfl, (broom_attachment_origin 1 le_rfl).symm⟩⟩
    have h₂ : IdentificationQuotient.IsPrescribedPair
        (gluLeft broomLabels (⊤ : ℕ∞))
        (@gluRight Broom broomIntrinsicMetric broom_fourPoint broom_hseg broomLabels (⊤ : ℕ∞))
        (broomPt 0 0) (broomLabels 3) :=
      ⟨⟨2, ENat.add_lt_top.mpr ⟨ENat.natCast_lt_top 2, ENat.one_lt_top⟩⟩,
       Or.inr ⟨(broom_attachment_origin 2 (by omega)).symm, rfl⟩⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h₁)
      (Relation.EqvGen.rel _ _ h₂)
  · rintro (h | ⟨i, hi | hi⟩)
    · exact (by have := broom_labels_spec.1 h; omega)
    · have hn : 2 = i.1 + 1 := broom_labels_spec.1 hi.1
      exact hne 3 (hi.2.trans (broom_attachment_origin i.1 (by omega)))
    · have hn : 3 = i.1 + 1 := broom_labels_spec.1 hi.2
      exact hne 2 (hi.1.trans (broom_attachment_origin i.1 (by omega)))

end BrownianLooptreeGluingSeparation
