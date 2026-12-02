/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.GluingSeparation
import BGWTest.GluingSeparationFixtures

/-!
# Infinite-gluing separation on a shrinking binary comb

The two examples test an identified pair and a separated pair in the intrinsic metric of the
embedded comb. The fixture module also checks the shrinking broom counterexample.
-/

open Set Filter Topology Metric
open BGW.MetricMeasure BGW.ContinuumTrees.RealTree
open scoped ENNReal NNReal Topology

namespace BrownianLooptreeGluingSeparation

private theorem continuous_radius_succ : Continuous (fun n : ℕ ↦ radius (n + 1)) :=
  continuous_of_discreteTopology

private theorem tendsto_radius_succ :
    Tendsto (fun n : ℕ ↦ radius (n + 1)) atTop (𝓝 0) :=
  tendsto_radius.comp (tendsto_add_atTop_nat 1)

private noncomputable def combArm (n : ℕ) (t : unitInterval) : Plane :=
  plane (radius (n + 1)) (t.1 * radius (n + 1))

private theorem continuous_combArm : Continuous (Function.uncurry combArm) := by
  apply continuous_plane
  · exact continuous_radius_succ.comp continuous_fst
  · exact (continuous_subtype_val.comp continuous_snd).mul
      (continuous_radius_succ.comp continuous_fst)

private noncomputable def combBase (t : unitInterval) : Plane := plane t.1 0

private theorem continuous_combBase : Continuous combBase :=
  continuous_plane continuous_subtype_val continuous_const

private def combArmSet : Set Plane :=
  insert (plane 0 0) (Set.range (Function.uncurry combArm))

private def combSet : Set Plane := Set.range combBase ∪ combArmSet

private theorem tendsto_comb_cocompact :
    Tendsto (Function.uncurry combArm) (cocompact (ℕ × unitInterval)) (𝓝 (plane 0 0)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendsto_radius_succ.eventually (gt_mem_nhds (half_pos hε)))
  refine hasBasis_cocompact.mem_iff.2 ⟨Set.Iic N ×ˢ Set.univ,
    (Set.finite_le_nat N).isCompact.prod isCompact_univ, ?_⟩
  rintro ⟨n, t⟩ hn
  have hNn : N < n := by simpa using hn
  have hr := hN n hNn.le
  have ht : 0 ≤ t.1 * radius (n + 1) := mul_nonneg t.2.1 (radius_nonneg _)
  have h1 := mul_le_of_le_one_left (radius_nonneg (n + 1)) t.2.2
  have hd := dist_plane_zero_le (radius (n + 1)) (t.1 * radius (n + 1))
  change dist (combArm n t) (plane 0 0) < ε
  rw [abs_of_nonneg (radius_nonneg _)] at hd
  rw [abs_of_nonneg ht] at hd
  exact hd.trans_lt (by linarith)

private theorem isCompact_combArmSet : IsCompact combArmSet :=
  tendsto_comb_cocompact.isCompact_insert_range_of_cocompact continuous_combArm

private theorem isCompact_combSet : IsCompact combSet :=
  (isCompact_range continuous_combBase).union isCompact_combArmSet

private abbrev Comb := ↥combSet

private def horizontal (u : Comb) : ℝ := u.1 0
private def height (u : Comb) : ℝ := u.1 1

private theorem plane_ext {p q : Plane} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem comb_ext {u v : Comb} (h₀ : horizontal u = horizontal v)
    (h₁ : height u = height v) : u = v :=
  Subtype.ext (plane_ext h₀ h₁)

private theorem comb_coordinates (u : Comb) :
    horizontal u ∈ Icc 0 1 ∧ 0 ≤ height u ∧
      (height u = 0 ∨ ∃ n : ℕ, horizontal u = radius (n + 1) ∧
        height u ≤ radius (n + 1)) := by
  rcases u with ⟨p, hp⟩
  rcases hp with ⟨t, rfl⟩ | (rfl | ⟨⟨n, t⟩, rfl⟩)
  · exact ⟨t.2, by simp [height, combBase], Or.inl (by simp [height, combBase])⟩
  · simp [horizontal, height]
  · refine ⟨⟨radius_nonneg _, radius_le_one _⟩, ?_, Or.inr ⟨n, rfl, ?_⟩⟩
    · exact mul_nonneg t.2.1 (radius_nonneg _)
    · exact mul_le_of_le_one_left (radius_nonneg _) t.2.2

private noncomputable def basePoint (x : ℝ) (hx : x ∈ Icc 0 1) : Comb :=
  ⟨plane x 0, Or.inl ⟨⟨x, hx⟩, rfl⟩⟩

private noncomputable def armPoint (n : ℕ) (y : ℝ) (hy : y ∈ Icc 0 (radius (n + 1))) :
    Comb := ⟨plane (radius (n + 1)) y, Or.inr (Or.inr
      ⟨(n, ⟨y / radius (n + 1), div_nonneg hy.1 (radius_nonneg _),
        (div_le_one (radius_pos _)).2 hy.2⟩), by
        simp [combArm, div_mul_cancel₀ y (radius_pos (n + 1)).ne']⟩)⟩

@[simp] private theorem horizontal_base (x : ℝ) (hx : x ∈ Icc 0 1) :
    horizontal (basePoint x hx) = x := plane_apply_zero _ _

@[simp] private theorem height_base (x : ℝ) (hx : x ∈ Icc 0 1) :
    height (basePoint x hx) = 0 := plane_apply_one _ _

@[simp] private theorem horizontal_arm (n : ℕ) (y : ℝ)
    (hy : y ∈ Icc 0 (radius (n + 1))) :
    horizontal (armPoint n y hy) = radius (n + 1) := plane_apply_zero _ _

@[simp] private theorem height_arm (n : ℕ) (y : ℝ) (hy : y ∈ Icc 0 (radius (n + 1))) :
    height (armPoint n y hy) = y := plane_apply_one _ _

private theorem columnPoint (u : Comb) {y : ℝ} (hy : y ∈ Icc 0 (height u)) :
    ∃ v : Comb, horizontal v = horizontal u ∧ height v = y := by
  obtain ⟨hx, _, hz | ⟨n, hn, hbound⟩⟩ := comb_coordinates u
  · have hy0 : y = 0 := by linarith [hy.1, hy.2]
    exact ⟨basePoint _ hx, by simp, by simp [hy0]⟩
  · have hpoint : y ∈ Icc 0 (radius (n + 1)) := ⟨hy.1, hy.2.trans hbound⟩
    exact ⟨armPoint n y hpoint, (horizontal_arm n y hpoint).trans hn.symm,
      height_arm n y hpoint⟩

/-- Horizontal travel occurs along the base. A vertical detour is needed only for
points with different horizontal coordinates. -/
private noncomputable def combDist (u v : Comb) : ℝ :=
  |horizontal u - horizontal v| +
    if horizontal u = horizontal v then |height u - height v| else height u + height v

private theorem combDist_same {u v : Comb} (h : horizontal u = horizontal v) :
    combDist u v = |height u - height v| := by simp [combDist, h]

private theorem combDist_diff {u v : Comb} (h : horizontal u ≠ horizontal v) :
    combDist u v = |horizontal u - horizontal v| + height u + height v := by
  simp [combDist, h, add_assoc]

private theorem combDist_comm (u v : Comb) : combDist u v = combDist v u := by
  by_cases h : horizontal u = horizontal v
  · rw [combDist_same h, combDist_same h.symm, abs_sub_comm]
  · rw [combDist_diff h, combDist_diff (Ne.symm h), abs_sub_comm]
    ring

private theorem height_le_dist (u v : Comb) : |height u - height v| ≤ combDist u v := by
  by_cases h : horizontal u = horizontal v
  · rw [combDist_same h]
  · rw [combDist_diff h]
    have hu := (comb_coordinates u).2.1
    have hv := (comb_coordinates v).2.1
    exact abs_le.2 ⟨by linarith [abs_nonneg (horizontal u - horizontal v)],
      by linarith [abs_nonneg (horizontal u - horizontal v)]⟩

private theorem horizontal_le_dist (u v : Comb) :
    |horizontal u - horizontal v| ≤ combDist u v := by
  by_cases h : horizontal u = horizontal v
  · simp [h, combDist_same h]
  · rw [combDist_diff h]
    linarith [(comb_coordinates u).2.1, (comb_coordinates v).2.1]

private theorem combDist_eq_zero (u v : Comb) (h : combDist u v = 0) : u = v := by
  apply comb_ext
  · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h ▸ horizontal_le_dist u v)
      (abs_nonneg _)))
  · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h ▸ height_le_dist u v)
      (abs_nonneg _)))

private noncomputable def radial (u : Comb) : ℝ := horizontal u + height u

private noncomputable def common (u v : Comb) : ℝ :=
  min (horizontal u) (horizontal v) +
    if horizontal u = horizontal v then min (height u) (height v) else 0

private theorem abs_sub_eq_min (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem combDist_radial (u v : Comb) :
    combDist u v = radial u + radial v - 2 * common u v := by
  by_cases h : horizontal u = horizontal v
  · rw [combDist_same h, abs_sub_eq_min]
    simp [radial, common, h]
    ring
  · rw [combDist_diff h, abs_sub_eq_min]
    simp [radial, common, h]
    ring

private theorem common_comm (u v : Comb) : common u v = common v u := by
  by_cases h : horizontal u = horizontal v
  · simp [common, h, min_comm]
  · simp [common, h, Ne.symm h, min_comm]

private theorem common_le_radial (u v : Comb) : common u v ≤ radial u := by
  have hv := (comb_coordinates u).2.1
  unfold common radial
  split_ifs
  · exact add_le_add (min_le_left _ _) (min_le_left _ _)
  · exact add_le_add (min_le_left _ _) hv

private theorem common_base_le (u v : Comb) :
    min (horizontal u) (horizontal v) ≤ common u v := by
  unfold common
  split_ifs
  · exact le_add_of_nonneg_right (le_min (comb_coordinates u).2.1 (comb_coordinates v).2.1)
  · simp

private theorem common_overlap (u v w : Comb) : min (common u v) (common v w) ≤ common u w := by
  by_cases huv : horizontal u = horizontal v
  · by_cases hvw : horizontal v = horizontal w
    · simp only [common, huv, hvw, ite_true, min_self]
      rcases min_le_iff.mp (radial_min_trans (height u) (height v) (height w)) with h | h
      · exact min_le_iff.mpr (Or.inl (by linarith))
      · exact min_le_iff.mpr (Or.inr (by linarith))
    · have hh : common v w = min (horizontal u) (horizontal w) := by simp [common, hvw, huv]
      refine (min_le_right _ _).trans ?_
      rw [hh]
      exact common_base_le u w
  · by_cases hvw : horizontal v = horizontal w
    · have hh : common u v = min (horizontal u) (horizontal w) := by
        rw [common, ite_eq_right huv, hvw, add_zero]
      refine (min_le_left _ _).trans ?_
      rw [hh]
      exact common_base_le u w
    · calc
        min (common u v) (common v w) =
            min (min (horizontal u) (horizontal v)) (min (horizontal v) (horizontal w)) := by
          simp [common, huv, hvw]
        _ ≤ _ := (radial_min_trans _ _ _).trans (common_base_le u w)

private theorem combDist_triangle (u v w : Comb) :
    combDist u w ≤ combDist u v + combDist v w := by
  have ho := common_overlap u v w
  have h₁ := common_le_radial v w
  have h₂ : common u v ≤ radial v := common_comm v u ▸ common_le_radial v u
  rw [combDist_radial u w, combDist_radial u v, combDist_radial v w]
  rcases min_le_iff.mp ho with h | h <;> linarith

private theorem combDist_fourPoint (u v w z : Comb) :
    combDist u v + combDist w z ≤
      max (combDist u w + combDist v z) (combDist u z + combDist v w) := by
  have ho : min (common u w + common v z) (common u z + common v w) ≤
      common u v + common w z := by
    apply pair_min_le
    · simpa only [common_comm w v] using common_overlap u w v
    · simpa only [common_comm z v] using common_overlap u z v
    · simpa only [common_comm w u] using common_overlap w u z
    · simpa only [common_comm w v] using common_overlap w v z
  simp only [combDist_radial]
  apply le_max_iff.mpr
  rcases min_le_iff.mp ho with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem planeDist_le_combDist (u v : Comb) : dist u.1 v.1 ≤ combDist u v := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  change Real.sqrt (dist (horizontal u) (horizontal v) ^ 2 +
    dist (height u) (height v) ^ 2) ≤ _
  simp only [Real.dist_eq]
  by_cases h : horizontal u = horizontal v
  · rw [combDist_same h, h, sub_self]
    simp [sq_abs, Real.sqrt_sq_eq_abs]
  · rw [combDist_diff h]
    apply Real.sqrt_le_iff.mpr
    have hv := (comb_coordinates v).2.1
    have hu := (comb_coordinates u).2.1
    refine ⟨by linarith [abs_nonneg (horizontal u - horizontal v)], ?_⟩
    have hsum : 0 ≤ height u + height v := add_nonneg hu hv
    have hxy := mul_nonneg (abs_nonneg (horizontal u - horizontal v)) hsum
    rw [sq_abs, sq_abs]
    have he := sq_abs (horizontal u - horizontal v)
    nlinarith [mul_nonneg hu hv]

private theorem combDist_at_base {u : Comb} (hu : height u = 0) (v : Comb) :
    combDist v u = |horizontal v - horizontal u| + |height v - height u| := by
  by_cases h : horizontal v = horizontal u
  · simp [combDist_same h, h]
  · simp [combDist_diff h, hu, abs_of_nonneg (comb_coordinates v).2.1]

private theorem combDist_continuousAt (u : Comb) :
    ContinuousAt (fun v : Comb ↦ combDist v u) u := by
  have h₀ : Continuous (fun v : Comb ↦ horizontal v) :=
    (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_subtype_val
  have h₁ : Continuous (fun v : Comb ↦ height v) :=
    (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_subtype_val
  by_cases hu : height u = 0
  · simp only [combDist_at_base hu]
    exact (((h₀.sub continuous_const).abs).add
      ((h₁.sub continuous_const).abs)).continuousAt
  have hupos : 0 < height u := lt_of_le_of_ne (comb_coordinates u).2.1 (Ne.symm hu)
  obtain ⟨n, hn, -⟩ := (comb_coordinates u).2.2.resolve_left hu
  have hnear : ∀ᶠ v : Comb in 𝓝 u,
      0 < height v ∧ |horizontal v - horizontal u| < radius (n + 1) - radius (n + 1 + 1) := by
    have hpos : ∀ᶠ v : Comb in 𝓝 u, 0 < height v := h₁.continuousAt (lt_mem_nhds hupos)
    have hcont : ContinuousAt (fun v ↦ |horizontal v - horizontal u|) u :=
      ((h₀.sub continuous_const).abs).continuousAt
    have hsmall := hcont.eventually_mem
      (gt_mem_nhds (show |horizontal u - horizontal u| <
        radius (n + 1) - radius (n + 1 + 1) by simpa using radius_gap_pos (n + 1)))
    exact hpos.and hsmall
  have he : (fun v : Comb ↦ combDist v u) =ᶠ[𝓝 u] fun v ↦ |height v - height u| := by
    filter_upwards [hnear] with v hv
    obtain ⟨m, hm, -⟩ := (comb_coordinates v).2.2.resolve_left hv.1.ne'
    have hmn : m = n := by
      by_contra hne
      have hgap := radius_gap_le (n := n + 1) (m := m + 1) (by omega)
      rw [← hm, abs_sub_comm] at hgap
      have hh := hv.2
      rw [hn] at hh
      exact (not_lt_of_ge hgap) hh
    rw [hmn] at hm
    exact combDist_same (hm.trans hn.symm)
  exact ((h₁.sub continuous_const).abs).continuousAt.congr he.symm

private theorem combDist_open (s : Set Comb) :
    IsOpen s ↔ ∀ u ∈ s, ∃ ε > 0, ∀ v, combDist u v < ε → v ∈ s := by
  constructor
  · intro hs u hu
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hs u hu
    refine ⟨ε, hε, fun v hv ↦ hb ?_⟩
    exact Metric.mem_ball.2 (by rw [dist_comm]; exact (planeDist_le_combDist u v).trans_lt hv)
  · intro hs
    apply Metric.isOpen_iff.2
    intro u hu
    obtain ⟨ε, hε, hb⟩ := hs u hu
    obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.1 (combDist_continuousAt u) ε hε
    refine ⟨δ, hδ, fun v hv ↦ hb v ?_⟩
    rw [combDist_comm]
    have hh := hlocal hv
    have hnonneg : 0 ≤ combDist v u := (abs_nonneg _).trans (horizontal_le_dist v u)
    have hd : combDist u u = 0 := by simp [combDist]
    simpa only [Real.dist_eq, hd, sub_zero, abs_of_nonneg hnonneg] using hh

@[instance_reducible] private noncomputable def combMetric : MetricSpace Comb :=
  MetricSpace.ofDistTopology combDist (fun u ↦ by simp [combDist])
    combDist_comm combDist_triangle combDist_open combDist_eq_zero

noncomputable local instance : MetricSpace Comb := combMetric

local instance : CompactSpace Comb :=
  ⟨isCompact_iff_isCompact_univ.1 isCompact_combSet⟩

private theorem comb_fourPoint : FourPoint Comb := combDist_fourPoint

private theorem comb_midpoint_ordered (u v : Comb) (hx : horizontal u ≤ horizontal v) :
    ∃ w, combDist u w = combDist u v / 2 ∧ combDist w v = combDist u v / 2 := by
  have hu := (comb_coordinates u).2.1
  have hv := (comb_coordinates v).2.1
  rcases lt_or_eq_of_le hx with hlt | he
  · let L := horizontal v - horizontal u
    have hL : 0 < L := sub_pos.mpr hlt
    have hd : combDist u v = L + height u + height v := by
      rw [combDist_diff hlt.ne, abs_of_neg (sub_neg.mpr hlt)]
      dsimp [L]
      ring
    let r := (L + height u + height v) / 2
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hr' : r ≤ L + height u + height v := by dsimp [r]; linarith
    rw [hd]
    change ∃ w, combDist u w = r ∧ combDist w v = r
    by_cases hru : r ≤ height u
    · obtain ⟨w, hw₀, hw₁⟩ := columnPoint u (y := height u - r)
        ⟨sub_nonneg.mpr hru, sub_le_self _ hr⟩
      refine ⟨w, ?_, ?_⟩
      · rw [combDist_same hw₀.symm, hw₁, sub_sub_cancel, abs_of_nonneg hr]
      · rw [combDist_diff (hw₀.trans_lt hlt).ne, hw₀, hw₁,
          abs_of_neg (sub_neg.mpr hlt)]
        dsimp [r, L]
        ring
    · by_cases hrL : r < height u + L
      · have hlo : horizontal u < horizontal u + (r - height u) := by linarith
        have hhi : horizontal u + (r - height u) < horizontal v := by
          dsimp [L] at hrL
          linarith
        let w := basePoint (horizontal u + (r - height u))
          ⟨(comb_coordinates u).1.1.trans hlo.le, hhi.le.trans (comb_coordinates v).1.2⟩
        have hw₀ : horizontal w = horizontal u + (r - height u) := horizontal_base _ _
        have hw₁ : height w = 0 := height_base _ _
        refine ⟨w, ?_, ?_⟩
        · rw [combDist_diff (hlo.trans_eq hw₀.symm).ne, hw₀, hw₁,
            abs_of_neg (sub_neg.mpr hlo)]
          ring
        · rw [combDist_diff (hw₀.trans_lt hhi).ne, hw₀, hw₁, abs_of_neg (sub_neg.mpr hhi)]
          dsimp [r, L]
          ring
      · obtain ⟨w, hw₀, hw₁⟩ := columnPoint v (y := r - height u - L)
          ⟨by linarith, by linarith⟩
        refine ⟨w, ?_, ?_⟩
        · rw [combDist_diff (hlt.trans_eq hw₀.symm).ne, hw₀, hw₁,
            abs_of_neg (sub_neg.mpr hlt)]
          dsimp [L]
          ring
        · rw [combDist_same hw₀, hw₁, abs_of_nonpos (by linarith)]
          dsimp [r]
          ring
  · let m := (height u + height v) / 2
    have hm : 0 ≤ m := by dsimp [m]; linarith
    have hm' : m ≤ max (height u) (height v) := by
      dsimp [m]
      linarith [le_max_left (height u) (height v), le_max_right (height u) (height v)]
    obtain ⟨w, hxw, hyw⟩ : ∃ w, horizontal w = horizontal u ∧ height w = m := by
      rcases le_total (height u) (height v) with h | h
      · rw [max_eq_right h] at hm'
        obtain ⟨w, hw, hyw⟩ := columnPoint v ⟨hm, hm'⟩
        exact ⟨w, hw.trans he.symm, hyw⟩
      · rw [max_eq_left h] at hm'
        exact columnPoint u ⟨hm, hm'⟩
    have ha : height u - m = (height u - height v) / 2 := by dsimp [m]; ring
    have hb : m - height v = (height u - height v) / 2 := by dsimp [m]; ring
    refine ⟨w, ?_, ?_⟩
    · rw [combDist_same hxw.symm, combDist_same he, hyw, ha, abs_div]
      norm_num
    · rw [combDist_same (hxw.trans he), combDist_same he, hyw, hb, abs_div]
      norm_num

private theorem comb_hseg : ∀ u v : Comb, ∃ γ, IsSegment u v γ := by
  intro a b
  refine exists_isSegment ?_ a b
  intro u v
  change ∃ w, combDist u w = combDist u v / 2 ∧ combDist w v = combDist u v / 2
  rcases le_total (horizontal u) (horizontal v) with h | h
  · exact comb_midpoint_ordered u v h
  · obtain ⟨w, h₁, h₂⟩ := comb_midpoint_ordered v u h
    exact ⟨w, by rwa [combDist_comm u w, combDist_comm u v],
      by rwa [combDist_comm w v, combDist_comm u v]⟩

private theorem comb_segment_eq_union_of_mem {u p v : Comb}
    (hp : p ∈ segment u v) : segment u v = segment u p ∪ segment p v := by
  obtain ⟨γ, hγ⟩ := comb_hseg u v
  have hmem := hp
  rw [segment_eq_image comb_fourPoint hγ] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  ext c; constructor
  · intro hc
    rw [segment_eq_image comb_fourPoint hγ] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    rcases le_total s t with hst | hst
    · apply Or.inl
      rw [mem_segment_iff, ← hpt, hγ.dist_left hs, hγ.dist_left ht,
        hγ.2.2 s hs t ht, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
    · apply Or.inr
      rw [mem_segment_iff, ← hpt, hγ.2.2 t ht s hs, hγ.dist_right hs,
        hγ.dist_right ht, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
  · rw [mem_segment_iff] at hmem
    change combDist u p + combDist p v = combDist u v at hmem
    intro hc; rcases hc with hc | hc
    · rw [mem_segment_iff] at hc ⊢
      change combDist u c + combDist c p = combDist u p at hc
      change combDist u c + combDist c v = combDist u v
      have htriangle := combDist_triangle c p v
      linarith [combDist_triangle u c v]
    · rw [mem_segment_iff] at hc ⊢
      change combDist p c + combDist c v = combDist p v at hc
      change combDist u c + combDist c v = combDist u v
      have htriangle := combDist_triangle u p c
      linarith [combDist_triangle u c v]

/-- For distinct comb arms, a geodesic is the union of its two vertical legs and its base leg. -/
private theorem comb_segment_eq_polygonal {u v : Comb} (h : horizontal u ≠ horizontal v) :
    let bu := basePoint (horizontal u) (comb_coordinates u).1
    let bv := basePoint (horizontal v) (comb_coordinates v).1
    segment u v = segment u bu ∪ segment bu bv ∪ segment bv v := by
  let bu := basePoint (horizontal u) (comb_coordinates u).1
  let bv := basePoint (horizontal v) (comb_coordinates v).1
  have hbu : horizontal bu = horizontal u := horizontal_base _ _
  have hbv : horizontal bv = horizontal v := horizontal_base _ _
  have huv : horizontal bu ≠ horizontal v := by rwa [hbu]
  have hbb : horizontal bu ≠ horizontal bv := by rwa [hbu, hbv]
  have hzu : height bu = 0 := height_base _ _
  have hzv : height bv = 0 := height_base _ _
  change segment u v = segment u bu ∪ segment bu bv ∪ segment bv v
  have hdu : combDist u bu = height u := by
    rw [combDist_same hbu.symm, height_base, sub_zero,
      abs_of_nonneg (comb_coordinates u).2.1]
  have hdv : combDist bv v = height v := by
    rw [combDist_same hbv, hzv, zero_sub, abs_neg,
      abs_of_nonneg (comb_coordinates v).2.1]
  have hup : bu ∈ segment u v := by
    rw [mem_segment_iff]
    change combDist u bu + combDist bu v = combDist u v
    rw [hdu, combDist_diff huv, combDist_diff h, hbu, hzu]
    ring
  have hbp : bv ∈ segment bu v := by
    rw [mem_segment_iff]
    change combDist bu bv + combDist bv v = combDist bu v
    rw [hdv, combDist_diff hbb, combDist_diff huv, hbu, hbv, hzu, hzv]
    ring
  rw [comb_segment_eq_union_of_mem hup, comb_segment_eq_union_of_mem hbp, Set.union_assoc]

/-- The arc-length parametrization between distinct comb arms has the polygonal path as image. -/
private theorem comb_image_eq_polygonal {u v : Comb} (h : horizontal u ≠ horizontal v) :
    let bu := basePoint (horizontal u) (comb_coordinates u).1
    let bv := basePoint (horizontal v) (comb_coordinates v).1
    ∃ γ, IsSegment u v γ ∧ γ '' Icc 0 (@dist Comb combMetric.toDist u v) =
      segment u bu ∪ segment bu bv ∪ segment bv v := by
  obtain ⟨γ, hγ⟩ := comb_hseg u v
  exact ⟨γ, hγ,
    (segment_eq_image comb_fourPoint hγ).symm.trans (comb_segment_eq_polygonal h)⟩

/-- Directions from a deleted point: towards the origin, right along the base, or up its arm. -/
private noncomputable def direction (p u : Comb) : Fin 3 :=
  if horizontal p = horizontal u ∧ height p < height u then 2
  else if height p = 0 ∧ horizontal p < horizontal u then 1
  else 0

private theorem direction_cases (p u : Comb) :
    (direction p u = 0 ↔
      ¬ (horizontal p = horizontal u ∧ height p < height u) ∧
      ¬ (height p = 0 ∧ horizontal p < horizontal u)) ∧
    (direction p u = 1 ↔ height p = 0 ∧ horizontal p < horizontal u) ∧
    (direction p u = 2 ↔ horizontal p = horizontal u ∧ height p < height u) := by
  by_cases hup : horizontal p = horizontal u ∧ height p < height u
  · have hright : ¬ (height p = 0 ∧ horizontal p < horizontal u) :=
      fun hr ↦ hr.2.ne hup.1
    rw [direction, ite_eq_left hup]
    simp only [Fin.reduceEq]
    tauto
  · rw [direction, ite_eq_right hup]
    by_cases hright : height p = 0 ∧ horizontal p < horizontal u
    · rw [ite_eq_left hright]
      simp only [Fin.reduceEq]
      tauto
    · rw [ite_eq_right hright]
      simp only [Fin.reduceEq]
      tauto

private theorem common_lt_of_direction_zero {p u : Comb} (hpu : p ≠ u)
    (h : direction p u = 0) : common p u < radial p := by
  obtain ⟨hu, hr⟩ := (direction_cases p u).1.mp h
  by_cases hx : horizontal p = horizontal u
  · have hy : height u < height p := lt_of_le_of_ne
      (le_of_not_gt (fun hy ↦ hu ⟨hx, hy⟩)) (fun hy ↦ hpu (comb_ext hx hy.symm))
    simp only [common, hx, min_self, ite_true, min_eq_right hy.le, radial]
    linarith
  · have hpy := (comb_coordinates p).2.1
    simp only [common, hx, ite_false, add_zero, radial]
    by_cases h0 : height p = 0
    · have hlt : horizontal u < horizontal p :=
        lt_of_le_of_ne (le_of_not_gt fun hlt ↦ hr ⟨h0, hlt⟩) (Ne.symm hx)
      rw [min_eq_right hlt.le, h0, add_zero]
      exact hlt
    · exact (min_le_left _ _).trans_lt (lt_add_of_pos_right _ (lt_of_le_of_ne hpy (Ne.symm h0)))

private theorem same_direction_avoids {p u v : Comb} (hu : u ≠ p) (hv : v ≠ p)
    (hdir : direction p u = direction p v) :
    p ∉ BGW.ContinuumTrees.RealTree.segment u v := by
  intro h
  change combDist u p + combDist p v = combDist u v at h
  rw [combDist_radial u p, combDist_radial p v, combDist_radial u v, common_comm u p] at h
  have hc : common p u + common p v = radial p + common u v := by linarith
  have hover := common_overlap u p v
  rw [common_comm u p] at hover
  have hcase : direction p u = 0 ∨ direction p u = 1 ∨ direction p u = 2 := by
    have hi := (direction p u).isLt
    omega
  rcases hcase with h₀ | h₁ | h₂
  · have hu' := common_lt_of_direction_zero hu.symm h₀
    have hv' := common_lt_of_direction_zero hv.symm (hdir ▸ h₀)
    rcases min_le_iff.mp hover with hh | hh <;> linarith
  · obtain ⟨hp, hpu⟩ := (direction_cases p u).2.1.mp h₁
    obtain ⟨-, hpv⟩ := (direction_cases p v).2.1.mp (hdir ▸ h₁)
    have hu' : common p u = radial p := by
      simp [common, radial, hpu.ne, min_eq_left hpu.le, hp]
    have hv' : common p v = radial p := by
      simp [common, radial, hpv.ne, min_eq_left hpv.le, hp]
    have hlt : radial p < common u v :=
      (by simpa [radial, hp] using lt_min hpu hpv :
        radial p < min (horizontal u) (horizontal v)).trans_le (common_base_le u v)
    linarith
  · obtain ⟨hpu, hyu⟩ := (direction_cases p u).2.2.mp h₂
    obtain ⟨hpv, hyv⟩ := (direction_cases p v).2.2.mp (hdir ▸ h₂)
    have hu' : common p u = radial p := by simp [common, radial, hpu, min_eq_left hyu.le]
    have hv' : common p v = radial p := by simp [common, radial, hpv, min_eq_left hyv.le]
    have hlt : radial p < common u v := by
      simp only [common, ← hpu, ← hpv, ite_true, min_self, radial]
      exact add_lt_add_right (lt_min hyu hyv) _
    linarith

private theorem components_eq_of_segment_avoids {p : Comb}
    (u v : ↥(({p} : Set Comb)ᶜ))
    (h : p ∉ BGW.ContinuumTrees.RealTree.segment u.1 v.1) :
    ConnectedComponents.mk u = ConnectedComponents.mk v := by
  obtain ⟨γ, hγ⟩ := comb_hseg u.1 v.1
  let I := Icc 0 (@dist Comb combMetric.toDist u.1 v.1)
  have hm : MapsTo γ I (({p} : Set Comb)ᶜ) := by
    intro t ht
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro he
    apply h
    rw [segment_eq_image comb_fourPoint hγ]
    exact ⟨t, ht, he⟩
  let path : I → ↥(({p} : Set Comb)ᶜ) := fun t ↦ ⟨γ t, hm t.2⟩
  have hγcont : Continuous (fun t : I ↦ γ t.1) :=
    continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
  have hcont : Continuous path := hγcont.subtype_mk _
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpre := isPreconnected_range hcont
  have hnonneg : 0 ≤ @dist Comb combMetric.toDist u.1 v.1 :=
    @dist_nonneg Comb combMetric.toPseudoMetricSpace u.1 v.1
  have hmem₀ : u ∈ range path :=
    ⟨⟨0, left_mem_Icc.mpr hnonneg⟩, Subtype.ext hγ.1⟩
  have hmem₁ : v ∈ range path :=
    ⟨⟨_, right_mem_Icc.mpr hnonneg⟩, Subtype.ext hγ.2.1⟩
  rw [ConnectedComponents.coe_eq_coe]
  exact connectedComponent_eq (hpre.subset_connectedComponent hmem₀ hmem₁)

private theorem degree_le_of_directions {k : ℕ} (p : Comb) (encode : Comb → Fin k)
    (hencode : ∀ u v, u ≠ p → v ≠ p →
      encode u = encode v → direction p u = direction p v) :
    degree p ≤ k := by
  let P := ↥(({p} : Set Comb)ᶜ)
  let rep : ConnectedComponents P → P :=
    fun c ↦ Classical.choose (ConnectedComponents.surjective_coe c)
  have hrep (c : ConnectedComponents P) : ConnectedComponents.mk (rep c) = c :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  let f : ConnectedComponents P → Fin k := fun c ↦ encode (rep c).1
  have hf : Function.Injective f := by
    intro c d he
    have hc : (rep c).1 ≠ p := (rep c).2
    have hd : (rep d).1 ≠ p := (rep d).2
    have hh := components_eq_of_segment_avoids (rep c) (rep d)
      (same_direction_avoids hc hd (hencode _ _ hc hd he))
    exact (hrep c).symm.trans (hh.trans (hrep d))
  have hcard := ENat.card_le_card_of_injective hf
  simpa only [degree, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hcard

private theorem comb_binary : IsBinary Comb := by
  intro p
  simpa using degree_le_of_directions p (direction p) (fun _ _ _ _ h ↦ h)

private theorem degree_arm_interior (n : ℕ) (y : ℝ) (hy : y ∈ Ioo 0 (radius (n + 1))) :
    degree (armPoint n y ⟨hy.1.le, hy.2.le⟩) = 2 := by
  let p := armPoint n y ⟨hy.1.le, hy.2.le⟩
  have hpy : height p = y := height_arm _ _ _
  have hn1 (u : Comb) : direction p u ≠ 1 := by
    intro h
    have hh := (direction_cases p u).2.1.mp h
    exact hy.1.ne' (hpy.symm.trans hh.1)
  apply le_antisymm
  · let f (u : Comb) : Fin 2 := if direction p u = 2 then 1 else 0
    have hf : ∀ u v, u ≠ p → v ≠ p → f u = f v → direction p u = direction p v := by
      intro u v _ _ h
      have hu := hn1 u
      have hv := hn1 v
      dsimp only [f] at h
      split_ifs at h <;> omega
    simpa using degree_le_of_directions p f hf
  · apply two_le_degree_of_mem_skeleton comb_fourPoint
    rw [mem_skeleton_iff]
    intro hp
    let lo := armPoint n 0 ⟨le_rfl, radius_nonneg _⟩
    let hi := armPoint n (radius (n + 1)) ⟨radius_nonneg _, le_rfl⟩
    have hlo : horizontal lo = horizontal p := rfl
    have hhi : horizontal p = horizontal hi := rfl
    have hly : height lo = 0 := height_arm _ _ _
    have hhy : height hi = radius (n + 1) := height_arm _ _ _
    have hseg : p ∈ BGW.ContinuumTrees.RealTree.segment lo hi := by
      change combDist lo p + combDist p hi = combDist lo hi
      rw [combDist_same hlo, combDist_same hhi, combDist_same (hlo.trans hhi), hly, hpy, hhy,
        abs_of_nonpos (by linarith [hy.1]), abs_of_nonpos (sub_nonpos.mpr hy.2.le),
        abs_of_nonpos (by linarith [radius_pos (n + 1)])]
      ring
    rcases hp lo hi hseg with h | h
    · exact hy.1.ne' (hpy.symm.trans ((congrArg height h).trans hly))
    · exact hy.2.ne (hpy.symm.trans ((congrArg height h).trans hhy))

private noncomputable def combLabels : ℕ → Comb
  | 0 => basePoint 1 ⟨zero_le_one, le_rfl⟩
  | n + 1 => armPoint n (radius (n + 1)) ⟨radius_nonneg _, le_rfl⟩

@[simp] private theorem horizontal_label (n : ℕ) : horizontal (combLabels n) = radius n := by
  cases n with
  | zero =>
    rw [show radius 0 = 1 by norm_num [radius]]
    exact horizontal_base 1 ⟨zero_le_one, le_rfl⟩
  | succ n => exact horizontal_arm n (radius (n + 1)) ⟨radius_nonneg _, le_rfl⟩

private theorem height_label_succ (n : ℕ) : height (combLabels (n + 1)) = radius (n + 1) :=
  height_arm n (radius (n + 1)) ⟨radius_nonneg _, le_rfl⟩

private theorem radius_strict {a b : ℕ} (h : a < b) : radius b < radius a :=
  lt_of_le_of_ne (radius_antitone h.le) (fun he ↦ h.ne (radius_injective he.symm))

private theorem comb_labels_injective : Function.Injective combLabels := by
  intro n m h
  exact radius_injective (by simpa using congrArg horizontal h)

local instance : Nontrivial Comb :=
  ⟨⟨combLabels 0, combLabels 1, fun h ↦ Nat.zero_ne_one (comb_labels_injective h)⟩⟩

private theorem tip_direction_zero (n : ℕ) (u : Comb) : direction (combLabels n) u = 0 := by
  apply (direction_cases _ _).1.mpr
  cases n with
  | zero =>
    have hlim := (comb_coordinates u).1.2
    have hu : horizontal u = 1 → height u = 0 := by
      intro hx
      rcases (comb_coordinates u).2.2 with h | ⟨k, hk, -⟩
      · exact h
      · have hr := radius_strict (show 0 < k + 1 by omega)
        have h1 : radius 0 = 1 := by norm_num [radius]
        rw [h1] at hr
        have he : radius (k + 1) = 1 := hk.symm.trans hx
        linarith
    have hx : horizontal (combLabels 0) = 1 := horizontal_base 1 ⟨zero_le_one, le_rfl⟩
    have hy : height (combLabels 0) = 0 := height_base 1 ⟨zero_le_one, le_rfl⟩
    rw [hx, hy]
    exact ⟨fun h ↦ h.2.ne' (hu h.1.symm), fun h ↦ hlim.not_gt h.2⟩
  | succ n =>
    rw [horizontal_label, height_label_succ]
    refine ⟨?_, fun h ↦ (radius_pos _).ne' h.1⟩
    rintro ⟨hx, hy⟩
    rcases (comb_coordinates u).2.2 with h | ⟨m, hm, hlim⟩
    · rw [h] at hy
      exact (radius_nonneg _).not_gt hy
    · rw [← hm, ← hx] at hlim
      exact hlim.not_gt hy

private theorem comb_label_degree (n : ℕ) : degree (combLabels n) = 1 := by
  apply (isLeaf_iff_degree_eq_one comb_fourPoint comb_hseg _).mp
  intro u v h
  by_contra! hne
  exact same_direction_avoids hne.1.symm hne.2.symm
    ((tip_direction_zero n u).trans (tip_direction_zero n v).symm) h

private theorem horizontal_lower_of_segment {u v p : Comb}
    (h : p ∈ BGW.ContinuumTrees.RealTree.segment u v) :
    min (horizontal u) (horizontal v) ≤ horizontal p := by
  by_contra! hlt
  have hu := hlt.trans_le (min_le_left (horizontal u) (horizontal v))
  have hv := hlt.trans_le (min_le_right (horizontal u) (horizontal v))
  change combDist u p + combDist p v = combDist u v at h
  rw [combDist_diff hu.ne', combDist_diff hv.ne, abs_of_pos (sub_pos.mpr hu),
    abs_of_neg (sub_neg.mpr hv)] at h
  have hp := (comb_coordinates p).2.1
  have hyu := (comb_coordinates u).2.1
  have hyv := (comb_coordinates v).2.1
  by_cases he : horizontal u = horizontal v
  · rw [combDist_same he] at h
    rcases le_total (height u) (height v) with hh | hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at h
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
      linarith
  · rw [combDist_diff he] at h
    rcases le_total (horizontal u) (horizontal v) with hh | hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at h
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
      linarith

private noncomputable def foot (i : ℕ) : Comb :=
  basePoint (radius i) ⟨radius_nonneg _, radius_le_one _⟩

private theorem comb_attachment (i : ℕ) (hi : 0 < i) :
    attachmentPoint comb_fourPoint comb_hseg combLabels i = foot i := by
  unfold attachmentPoint
  symm
  apply eq_spanProjection
  · simp only [span, Set.mem_iUnion]
    refine ⟨⟨0, by omega⟩, ⟨i, by omega⟩, ?_⟩
    change combDist (combLabels 0) (foot i) + combDist (foot i) (combLabels i) =
      combDist (combLabels 0) (combLabels i)
    have hf : horizontal (foot i) = horizontal (combLabels i) :=
      (horizontal_base _ _).trans (horizontal_label i).symm
    have hh : horizontal (combLabels i) < horizontal (combLabels 0) := by
      simpa using radius_strict hi
    have hz : height (foot i) = 0 := height_base _ _
    rw [combDist_diff (hf.trans_lt hh).ne', combDist_same hf, combDist_diff hh.ne',
      hf, hz, zero_sub, abs_neg, abs_of_nonneg (comb_coordinates (combLabels i)).2.1]
    ring
  · intro q hq
    simp only [span, Set.mem_iUnion] at hq
    obtain ⟨a, b, hab⟩ := hq
    have hlo : radius i ≤ horizontal q := by
      apply le_trans _ (horizontal_lower_of_segment hab)
      apply le_min
      · rw [horizontal_label]
        apply radius_antitone
        omega
      · rw [horizontal_label]
        apply radius_antitone
        omega
    have hlt : radius (i + 1) < radius i := radius_strict (by omega)
    have hf : horizontal (foot i) = radius i := horizontal_base _ _
    have hz : height (foot i) = 0 := height_base _ _
    have hg : horizontal (combLabels (i + 1)) = radius (i + 1) := horizontal_label _
    have h₁ : horizontal (combLabels (i + 1)) < horizontal (foot i) := by simpa [hf, hg]
    have h₂ : horizontal (combLabels (i + 1)) < horizontal q := by
      rw [hg]
      exact hlt.trans_le hlo
    change combDist (combLabels (i + 1)) (foot i) ≤ combDist (combLabels (i + 1)) q
    rw [combDist_diff h₁.ne, combDist_diff h₂.ne, abs_of_neg (sub_neg.mpr h₁),
      abs_of_neg (sub_neg.mpr h₂), hz, hf]
    linarith [(comb_coordinates q).2.1]

private abbrev combPairs :=
  IdentificationQuotient.IsPrescribedPair (gluLeft combLabels (⊤ : ℕ∞))
    (gluRight comb_fourPoint comb_hseg combLabels (⊤ : ℕ∞))

private noncomputable abbrev combProj :=
  gluProj comb_fourPoint comb_hseg combLabels (⊤ : ℕ∞)

example : IsClosed {w : Comb × Comb | Relation.EqvGen combPairs w.1 w.2} :=
  isClosed_eqvGen_gluPair comb_fourPoint comb_hseg combLabels
    comb_labels_injective comb_label_degree comb_binary

example : combProj (combLabels 0) = combProj (combLabels 1) ∧
    dist (combProj (combLabels 0)) (combProj (combLabels 1)) = 0 := by
  let i : GluIndex (⊤ : ℕ∞) := ⟨0, by simp⟩
  have hpair : combPairs (combLabels 0) (combLabels 1) :=
    ⟨i, Or.inr ⟨(attachmentPoint_zero comb_fourPoint comb_hseg combLabels).symm, rfl⟩⟩
  have he := Relation.EqvGen.rel _ _ hpair
  exact ⟨(gluProj_eq_iff comb_fourPoint comb_hseg combLabels comb_labels_injective
    comb_label_degree comb_binary _ _).2 he,
    (dist_gluProj_eq_zero_iff_eqvGen comb_fourPoint comb_hseg combLabels comb_labels_injective
      comb_label_degree comb_binary _ _).2 he⟩

private noncomputable def limitPoint : Comb := basePoint 0 ⟨le_rfl, zero_le_one⟩
private noncomputable def unpairedPoint : Comb := basePoint (3 / 4) (by norm_num)

private theorem comb_labels_tendsto_limit : Tendsto combLabels atTop (𝓝 limitPoint) := by
  apply (@Metric.tendsto_nhds Comb ℕ combMetric.toPseudoMetricSpace _ _ _).2
  intro ε hε
  filter_upwards [tendsto_radius.eventually (gt_mem_nhds (half_pos hε)),
    eventually_ge_atTop (1 : ℕ)] with n hnear hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hx : horizontal limitPoint = 0 := horizontal_base _ _
  have hy : height limitPoint = 0 := height_base _ _
  have hneq : horizontal (combLabels (k + 1)) ≠ horizontal limitPoint := by
    rw [hx, horizontal_label]
    exact (radius_pos _).ne'
  change combDist (combLabels (k + 1)) limitPoint < ε
  rw [combDist_diff hneq, hx, hy, horizontal_label, height_label_succ, sub_zero,
    abs_of_pos (radius_pos _)]
  change radius (k + 1) < ε / 2 at hnear
  linarith

private theorem degree_limitPoint : degree limitPoint = 1 := by
  apply (isLeaf_iff_degree_eq_one comb_fourPoint comb_hseg _).mp
  intro u v h
  by_contra! hne
  have hdir (w : Comb) (hw : w ≠ limitPoint) : direction limitPoint w = 1 := by
    apply (direction_cases _ _).2.1.mpr
    refine ⟨height_base _ _, ?_⟩
    change (plane 0 0) 0 < horizontal w
    have hpos : 0 < horizontal w := by
      refine lt_of_le_of_ne (comb_coordinates w).1.1 ?_
      intro hx
      have hy : height w = 0 := by
        rcases (comb_coordinates w).2.2 with hy | ⟨k, hk, -⟩
        · exact hy
        · exact ((radius_pos _).ne' (hk.symm.trans hx.symm)).elim
      exact hw (comb_ext (hx.symm.trans (horizontal_base _ _).symm)
        (hy.trans (height_base _ _).symm))
    simpa only [plane_apply_zero] using hpos
  exact same_direction_avoids hne.1.symm hne.2.symm
    ((hdir u hne.1.symm).trans (hdir v hne.2.symm).symm) h

private theorem base_unpaired (q : Comb) (hq : horizontal q = 0 ∨ horizontal q = 3 / 4) :
    (∀ n, q ≠ combLabels n) ∧
      ∀ i, q ≠ attachmentPoint comb_fourPoint comb_hseg combLabels i := by
  have hn (n : ℕ) : horizontal q ≠ radius n := by
    rcases hq with h | h
    · rw [h]
      exact (radius_pos n).ne
    · cases n with
      | zero => norm_num [h, radius]
      | succ n =>
        have hr := radius_antitone (show 1 ≤ n + 1 by omega)
        have hhalf : radius 1 = 1 / 2 := by norm_num [radius]
        rw [hhalf] at hr
        rw [h]
        linarith
  have hlabel (n : ℕ) : q ≠ combLabels n := by
    intro h
    exact hn n (by simpa using congrArg horizontal h)
  refine ⟨hlabel, ?_⟩
  intro i
  cases i with
  | zero => simpa only [attachmentPoint_zero] using hlabel 0
  | succ i =>
    rw [comb_attachment (i + 1) (by omega)]
    intro h
    exact hn (i + 1) ((congrArg horizontal h).trans (horizontal_base _ _))

example : (∀ n, unpairedPoint ≠ combLabels n) ∧
    ∀ i, unpairedPoint ≠ attachmentPoint comb_fourPoint comb_hseg combLabels i :=
  base_unpaired unpairedPoint (Or.inr (horizontal_base _ _))

example : combProj limitPoint ≠ combProj unpairedPoint ∧
    dist (combProj limitPoint) (combProj unpairedPoint) ≠ 0 := by
  have ha := base_unpaired limitPoint (Or.inl (horizontal_base _ _))
  have hne : ¬ Relation.EqvGen combPairs limitPoint unpairedPoint := by
    intro h
    rcases (eqvGen_gluPair_iff comb_fourPoint comb_hseg combLabels comb_labels_injective
        comb_label_degree comb_binary _ _).1 h with hab | ⟨i, hi | hi⟩
    · have hzero : horizontal limitPoint = 0 := horizontal_base _ _
      have hthree : horizontal unpairedPoint = 3 / 4 := horizontal_base _ _
      have hc := hzero.symm.trans ((congrArg horizontal hab).trans hthree)
      norm_num at hc
    · exact ha.1 _ hi.1
    · exact ha.2 _ hi.1
  exact ⟨fun h ↦ hne ((gluProj_eq_iff comb_fourPoint comb_hseg combLabels comb_labels_injective
    comb_label_degree comb_binary _ _).1 h),
    fun h ↦ hne ((dist_gluProj_eq_zero_iff_eqvGen comb_fourPoint comb_hseg combLabels
      comb_labels_injective comb_label_degree comb_binary _ _).1 h)⟩

end BrownianLooptreeGluingSeparation
