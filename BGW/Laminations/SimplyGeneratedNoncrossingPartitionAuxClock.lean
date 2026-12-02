/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.CadlagApproximation
import BGW.Laminations.CadlagApproximationAux
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Index clock for the child chords

Full-word grid times locate step-path values and jumps. The child clock
rescales indices by the number of nonroot vertices.
-/

namespace BGW.Laminations.SimplyGeneratedNoncrossingPartition

open Set Filter Topology BGW.Skorokhod

noncomputable section

/-- A tree word is nonempty. -/
public theorem tree_length_pos {x : List ℤ} (hx : IsTreeExcursion x) : 0 < x.length := by
  by_contra! h
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have hs := hx.2.1
  simp [hnil] at hs

/-- The time of prefix `i` on the full-word clock. For the empty word, the only
allowed index is `i = 0`, and the time is zero. -/
@[expose] public def gridTime (x : List ℤ) (i : ℕ) (hi : i ≤ x.length) : unitInterval :=
  ⟨(i : ℝ) / x.length, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    by_cases h : x.length = 0
    · simp [h]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (by exact_mod_cast hi)⟩

/-- A time has a bounded full-clock prefix index. -/
public theorem le_gridIndex (x : List ℤ) (t : unitInterval) :
    ⌊(x.length : ℝ) * (t : ℝ)⌋₊ ≤ x.length :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _))

/-- The full clock recovers its grid indices. -/
public theorem gridIndex_gridTime (x : List ℤ) (h : 0 < x.length) {i : ℕ}
    (hi : i ≤ x.length) :
    ⌊(x.length : ℝ) * (gridTime x i hi : ℝ)⌋₊ = i := by
  change ⌊(x.length : ℝ) * ((i : ℝ) / x.length)⌋₊ = i
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.ne'), Nat.floor_natCast]

/-- The step path evaluates to the scaled prefix sum on the grid. -/
public theorem stepPath_gridTime (x : List ℤ) (B : ℝ) (h : 0 < x.length)
    {i : ℕ} (hi : i ≤ x.length) :
    stepPath x B (gridTime x i hi) = ((x.take i).sum : ℝ) / B := by
  change ((x.take ⌊(x.length : ℝ) * (gridTime x i hi : ℝ)⌋₊).sum : ℝ) / B = _
  rw [gridIndex_gridTime x h hi]

/-- The left limit reads the prefix just before the grid index. -/
public theorem leftLim_stepPath (x : List ℤ) (B : ℝ) (h : 0 < x.length)
    {t : unitInterval} (ht : 0 < t) :
    Function.leftLim (stepPath x B) t =
      ((x.take (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B := by
  let a : unitInterval → ℝ := fun r => x.length * (r : ℝ)
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun _ _ hlt => mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr h)
  have hlim : Tendsto a (𝓝[<] t) (𝓝[<] (a t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with r hr using hmono hr⟩
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a t)).comp hlim
  change Tendsto (fun r : unitInterval => ((x.take ⌊a r⌋₊).sum : ℝ) / B)
    (𝓝[<] t) (𝓝 (((x.take (⌈a t⌉ - 1).toNat).sum : ℝ) / B))
  simpa only [Function.comp_def, Int.floor_toNat] using
    (tendsto_pure_nhds (fun j : ℤ => ((x.take j.toNat).sum : ℝ) / B) _).comp hfloor

/-- A positive jump occurs at the end of a non-leaf step. -/
public theorem stepPath_jump_grid (x : List ℤ) (B : ℝ) (hB : 0 < B) (h : 0 < x.length)
    {t : unitInterval} (hj : 0 < pathJump (stepPath x B) t) :
    ∃ l : ℕ, ∃ hl : l < x.length, t = gridTime x (l + 1) hl ∧
      Function.leftLim (stepPath x B) t = ((x.take l).sum : ℝ) / B ∧ x[l] ≠ -1 := by
  let a := (x.length : ℝ) * (t : ℝ)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hleft := leftLim_stepPath x B h (pos_of_pathJump_pos _ hj)
  have hf : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have hc : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have hfc : ⌈a⌉ - 1 ≤ ⌊a⌋ := by
    have := Int.ceil_lt_add_one a
    have := Int.lt_floor_add_one a
    have : (⌈a⌉ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
    have : ⌈a⌉ < ⌊a⌋ + 2 := by exact_mod_cast this
    omega
  have hne : (⌈a⌉ - 1).toNat ≠ ⌊a⌋₊ := by
    intro hsame
    rw [pathJump, hleft] at hj
    change 0 < ((x.take ⌊a⌋₊).sum : ℝ) / B -
      ((x.take (⌈a⌉ - 1).toNat).sum : ℝ) / B at hj
    rw [hsame, sub_self] at hj
    exact (lt_irrefl _) hj
  have hf' : ⌊a⌋.toNat = ⌊a⌋₊ := Int.floor_toNat a
  have hceil : ⌈a⌉ = ⌊a⌋ := by
    by_contra hneq
    have hle : ⌊a⌋ ≤ ⌈a⌉ := Int.floor_le_ceil a
    have heq : ⌈a⌉ - 1 = ⌊a⌋ := by omega
    exact hne (heq ▸ hf')
  have haeq : a = (⌊a⌋₊ : ℝ) := by
    rw [hceil] at hc
    rw [← Int.natCast_floor_eq_floor ha] at hf hc
    exact le_antisymm hc hf
  let l := ⌊a⌋₊ - 1
  have hn : 0 < ⌊a⌋₊ := by
    have ha' : 0 < a := mul_pos (Nat.cast_pos.mpr h) (pos_of_pathJump_pos _ hj)
    rw [haeq] at ha'
    exact_mod_cast ha'
  have hln : l + 1 = ⌊a⌋₊ := Nat.sub_add_cancel hn
  have hl : l < x.length := by
    have hg : ⌊a⌋₊ ≤ x.length := le_gridIndex x t
    omega
  have ht : t = gridTime x (l + 1) hl := by
    apply Subtype.ext
    change (t : ℝ) = ((l + 1 : ℕ) : ℝ) / x.length
    rw [hln, ← haeq]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.ne')).symm
  have hL : Function.leftLim (stepPath x B) t = ((x.take l).sum : ℝ) / B := by
    rw [hleft]
    change ((x.take (⌈a⌉ - 1).toNat).sum : ℝ) / B = _
    rw [hceil, ← Int.natCast_floor_eq_floor ha]
    simp [l]
  refine ⟨l, hl, ht, hL, ?_⟩
  intro heq
  rw [pathJump, hL, ht, stepPath_gridTime x B h hl, List.sum_take_succ x l hl, heq] at hj
  have hneg := sub_pos.mp hj
  have hlt := (div_lt_div_iff_of_pos_right hB).mp hneg
  exact (by exact_mod_cast hlt : (x.take l).sum < (x.take l).sum + -1).not_ge (by omega)

/-- A first lower level is reached in one downward step. -/
public theorem exists_levelSuccessor_before {x : List ℤ}
    (hx : ∀ y ∈ x, -1 ≤ y) {l b : ℕ} (hlb : l ≤ b) (hb : b ≤ x.length)
    (hdrop : (x.take b).sum < (x.take l).sum) :
    ∃ m, l < m ∧ m ≤ b ∧ IsLevelSuccessor x l m := by
  classical
  have hex : ∃ m, l ≤ m ∧ (x.take m).sum < (x.take l).sum := ⟨b, hlb, hdrop⟩
  let m := Nat.find hex
  obtain ⟨hlm, hlt⟩ := Nat.find_spec hex
  have hmb : m ≤ b := Nat.find_min' hex ⟨hlb, hdrop⟩
  change (x.take m).sum < (x.take l).sum at hlt
  have hlm' : l < m := lt_of_le_of_ne hlm fun h =>
    hlt.ne (congrArg (fun i => (x.take i).sum) h.symm)
  have hprev : (x.take l).sum ≤ (x.take (m - 1)).sum := by
    by_contra! h
    exact Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
  have hidx : m - 1 < x.length := by omega
  have hstep := List.sum_take_succ x (m - 1) hidx
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hstep
  have hge := hx _ (List.getElem_mem hidx)
  refine ⟨m, hlm', hmb, hlm, by omega, ?_⟩
  intro j hlj hjm hEq
  exact Nat.find_min hex hjm ⟨hlj, by omega⟩

/-- All intermediate prefixes lie above the successor level. -/
public theorem prefix_ge_of_levelSuccessor {x : List ℤ} (hx : ∀ y ∈ x, -1 ≤ y)
    {l m j : ℕ} (hm : m ≤ x.length) (hs : IsLevelSuccessor x l m)
    (hlj : l ≤ j) (hjm : j ≤ m) : (x.take m).sum ≤ (x.take j).sum := by
  rcases hjm.lt_or_eq with hjm | rfl
  · by_contra! h
    obtain ⟨k, _, hkj, hk⟩ := exists_levelSuccessor_before hx hlj (hjm.le.trans hm)
      (lt_of_lt_of_le h (by rw [hs.2.1]; omega))
    exact hs.2.2 k hk.1 (hkj.trans_lt hjm) hk.2.1
  · exact le_rfl

/-- The clamped label clock with denominator `n`. Denominator zero gives time zero. -/
@[expose] public def indexTime (n i : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((i : ℝ) / (n : ℝ))

/-- The clamp has no effect on a bounded index. -/
public theorem coe_indexTime {n i : ℕ} (hi : i ≤ n) :
    (indexTime n i : ℝ) = (i : ℝ) / n := by
  have h : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hn : n = 0
    · simp [hn]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (by exact_mod_cast hi)
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

/-- The child clock moves every vertex by at most one full grid interval. -/
public theorem dist_indexTime_gridTime (x : List ℤ) {i : ℕ} (hi : i ≤ x.length - 1)
    (hj : i ≤ x.length) :
    dist (indexTime (x.length - 1) i) (gridTime x i hj) ≤ 1 / (x.length : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq, coe_indexTime hi]
  change |(i : ℝ) / (x.length - 1 : ℕ) - (i : ℝ) / x.length| ≤ _
  by_cases hn : x.length ≤ 1
  · have hzero : i = 0 := by omega
    subst i
    simp
  have hp : (0 : ℝ) < (x.length - 1 : ℕ) := by exact_mod_cast (show 0 < x.length - 1 by omega)
  have hN : (0 : ℝ) < (x.length : ℝ) := by exact_mod_cast (show 0 < x.length by omega)
  have hsub : ((x.length - 1 : ℕ) : ℝ) = (x.length : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ x.length by omega), Nat.cast_one]
  rw [show (i : ℝ) / (x.length - 1 : ℕ) - (i : ℝ) / x.length =
    ((i : ℝ) / (x.length - 1 : ℕ)) / x.length by
      rw [hsub]
      have hN' : (x.length : ℝ) - 1 ≠ 0 := hsub ▸ hp.ne'
      field_simp [hN.ne', hN']
      ring]
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((div_le_one hp).mpr (by exact_mod_cast hi)) hN.le

/-- The roundoff of an index tends to zero when the word lengths diverge. -/
public theorem tendsto_mesh {x : ℕ → List ℤ}
    (hx : Tendsto (fun n => (x n).length) atTop atTop) :
    Tendsto (fun n => 1 / ((x n).length : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_apply, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hx) :
      Tendsto ((fun r : ℝ => r⁻¹) ∘ Nat.cast ∘ fun n => (x n).length) atTop (𝓝 0))

/-- The limit of child times also gives the limit at the full-clock index, with at most
one additional step back to the parent's prejump index. -/
public theorem tendsto_gridTime_of_indexTime {x : ℕ → List ℤ} {i j : ℕ → ℕ}
    (hi : ∀ n, i n ≤ (x n).length - 1) (hj : ∀ n, j n ≤ (x n).length)
    (hji : ∀ n, j n ≤ i n) (hij : ∀ n, i n ≤ j n + 1)
    (hx : Tendsto (fun n => (x n).length) atTop atTop) {s : unitInterval}
    (hs : Tendsto (fun n => indexTime ((x n).length - 1) (i n)) atTop (𝓝 s)) :
    Tendsto (fun n => gridTime (x n) (j n) (hj n)) atTop (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hs (ε / 2) (half_pos hε),
    (tendsto_mesh hx).eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity))] with n hn hsn
  let hb : i n ≤ (x n).length := (hi n).trans (Nat.sub_le _ _)
  have hc := dist_indexTime_gridTime (x n) (hi n) hb
  have hd : dist (gridTime (x n) (j n) (hj n)) (gridTime (x n) (i n) hb) ≤
      1 / ((x n).length : ℝ) := by
    change |(j n : ℝ) / (x n).length - (i n : ℝ) / (x n).length| ≤ _
    have hnon : (j n : ℝ) - (i n : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hji n)
    rw [← sub_div, abs_div, abs_of_nonpos hnon, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : (i n : ℝ) ≤ (j n : ℝ) + 1 := by exact_mod_cast hij n
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have H := dist_triangle (gridTime (x n) (j n) (hj n)) (gridTime (x n) (i n) hb)
    (indexTime ((x n).length - 1) (i n))
  rw [dist_comm (gridTime (x n) (i n) hb)] at H
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end

end BGW.Laminations.SimplyGeneratedNoncrossingPartition
