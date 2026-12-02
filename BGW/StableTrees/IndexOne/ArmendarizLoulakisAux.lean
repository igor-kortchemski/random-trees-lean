/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Karamata
public import BGW.Analysis.RegularVariation.SlowVariation
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary tail estimates for the index-one Cauchy adapters

Provides shifted-series comparison, telescoping, and regular-variation estimates used by the
Armendáriz–Loulakis adapters.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne.ArmendarizLoulakisAux

open Filter MeasureTheory BGW.Analysis.RegularVariation.SlowVariation
open BGW.Analysis.RegularVariation
open scoped BigOperators Topology

/-- The tail of a sequence, reindexed to start at zero. -/
noncomputable def natTail (u : ℕ → ℝ) (r : ℕ) : ℝ := ∑' j : ℕ, u (r + j)

/-- Summability is inherited by every shifted tail. -/
theorem summable_natTail {u : ℕ → ℝ} (hu : Summable u) (r : ℕ) :
    Summable (fun j : ℕ => u (r + j)) := by
  simpa only [add_comm] using (summable_nat_add_iff r).2 hu

/-- Tail equivalence follows from termwise equivalence for nonnegative summable sequences. -/
theorem tendsto_natTail_div_natTail {u v : ℕ → ℝ}
    (hu : Summable u) (hv : Summable v)
    (huv : Tendsto (fun k => u k / v k) atTop (𝓝 1))
    (hvpos : ∀ᶠ k in atTop, 0 < v k) (htail : ∀ r, 0 < natTail v r) :
    Tendsto (fun r => natTail u r / natTail v r) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    let δ := (1 - l) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlδ : l < 1 - δ := by dsimp [δ]; linarith
    have hratio : ∀ᶠ k in atTop, 1 - δ < u k / v k :=
      huv.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hratio.and hvpos)
    filter_upwards [eventually_ge_atTop N] with r hr
    have hterm : ∀ j : ℕ, (1 - δ) * v (r + j) ≤ u (r + j) := by
      intro j
      have hk := hN (r + j) (hr.trans (Nat.le_add_right _ _))
      exact ((lt_div_iff₀ hk.2).1 hk.1).le
    have hsum : (1 - δ) * natTail v r ≤ natTail u r := by
      unfold natTail
      rw [← tsum_mul_left]
      exact ((summable_natTail hv r).mul_left (1 - δ)).tsum_le_tsum hterm
        (summable_natTail hu r)
    exact hlδ.trans_le ((le_div_iff₀ (htail r)).2 hsum)
  · intro l hl
    let δ := (l - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlδ : 1 + δ < l := by dsimp [δ]; linarith
    have hratio : ∀ᶠ k in atTop, u k / v k < 1 + δ :=
      huv.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hratio.and hvpos)
    filter_upwards [eventually_ge_atTop N] with r hr
    have hterm : ∀ j : ℕ, u (r + j) ≤ (1 + δ) * v (r + j) := by
      intro j
      have hk := hN (r + j) (hr.trans (Nat.le_add_right _ _))
      exact ((div_lt_iff₀ hk.2).1 hk.1).le
    have hsum : natTail u r ≤ (1 + δ) * natTail v r := by
      unfold natTail
      rw [← tsum_mul_left]
      exact (summable_natTail hu r).tsum_le_tsum hterm
        ((summable_natTail hv r).mul_left (1 + δ))
    exact ((div_le_iff₀ (htail r)).2 hsum).trans_lt hlδ

private theorem hasSum_telescoping {d : ℝ} (hd : 0 < d) :
    HasSum (fun j : ℕ => 1 / ((d + j) * (d + j + 1))) (1 / d) := by
  have hnonneg : ∀ j : ℕ, 0 ≤ 1 / ((d + j) * (d + j + 1)) := by
    intro j
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, 1 / ((d + j) * (d + j + 1)) =
      1 / d - 1 / (d + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hdN : d + (N : ℝ) ≠ 0 := by positivity
        have hdN1 : d + (N : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hd.ne', hdN, hdN1]
        ring
  simp_rw [hsum]
  have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / (d + N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by simpa [add_comm] using
        tendsto_atTop_add_const_right atTop d tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub hzero

/-- The normalized inverse-square tail tends to one. -/
theorem tendsto_nat_mul_inv_sq_tail :
    Tendsto (fun r : ℕ => (r : ℝ) * natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2) r)
      atTop (𝓝 1) := by
  have hsq : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := by
    simp [one_div]
  have hlow : ∀ᶠ r : ℕ in atTop, 1 ≤ (r : ℝ) *
      natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2) r := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have htail := (hasSum_telescoping hr0).tsum_eq
    have hle : natTail (fun k : ℕ => 1 / ((k : ℝ) * (k + 1))) r ≤
        natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2) r := by
      unfold natTail
      simp only [Nat.cast_add]
      have hbig : Summable (fun j : ℕ => 1 / ((r : ℝ) + j) ^ 2) := by
        simpa only [Nat.cast_add] using summable_natTail hsq r
      apply (hasSum_telescoping hr0).summable.tsum_le_tsum _ hbig
      intro j
      have hk : (0 : ℝ) < (r + j : ℕ) := by positivity
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_two]
      have : ((r : ℝ) + j) ≤ (r : ℝ) + j + 1 := by norm_num
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have heq : natTail (fun k : ℕ => 1 / ((k : ℝ) * (k + 1))) r = 1 / r := by
      unfold natTail
      convert htail using 1 with j
      push_cast
      ring
    rw [heq] at hle
    have hm := mul_le_mul_of_nonneg_left hle hr0.le
    simpa [hr0.ne'] using hm
  have hupp : ∀ᶠ r : ℕ in atTop, (r : ℝ) *
      natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2) r ≤ (r : ℝ) / ((r : ℝ) - 1) := by
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hr0 : (0 : ℝ) < (r : ℝ) - 1 := by
      have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
      linarith
    have hrpos : (0 : ℝ) < r := by linarith
    have htail := (hasSum_telescoping hr0).tsum_eq
    have hle : natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2) r ≤
        natTail (fun k : ℕ => 1 / ((k : ℝ) * (k - 1))) r := by
      unfold natTail
      simp only [Nat.cast_add]
      have hsmall : Summable (fun j : ℕ => 1 / ((r : ℝ) + j) ^ 2) := by
        simpa only [Nat.cast_add] using summable_natTail hsq r
      have hbig : Summable (fun j : ℕ =>
          1 / (((r : ℝ) + j) * ((r : ℝ) + j - 1))) := by
        apply (hasSum_telescoping hr0).summable.congr
        intro j
        congr 1
        ring
      apply hsmall.tsum_le_tsum _ hbig
      intro j
      have hk : (0 : ℝ) < (r : ℝ) + j - 1 := by
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      have hden : 0 < ((r : ℝ) + j) * ((r : ℝ) + j - 1) :=
        mul_pos (by positivity) hk
      apply one_div_le_one_div_of_le hden
      rw [pow_two]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      nlinarith
    have heq : natTail (fun k : ℕ => 1 / ((k : ℝ) * (k - 1))) r = 1 / ((r : ℝ) - 1) := by
      unfold natTail
      convert htail using 1 with j
      push_cast
      ring_nf
    rw [heq] at hle
    simpa only [one_div, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hle hrpos.le
  have hright : Tendsto (fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) atTop (𝓝 1) := by
    have hzero : Tendsto (fun r : ℕ => (1 : ℝ) / ((r : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add hzero
    rw [add_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hr0 : (r : ℝ) - 1 ≠ 0 := by
      have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
      linarith
    field_simp [hr0]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright hlow hupp

/-- A shifted tail splits into a finite interval and a later shifted tail. -/
theorem natTail_eq_sum_Ico_add_natTail {u : ℕ → ℝ} (hu : Summable u) {r K : ℕ}
    (hrK : r ≤ K) :
    natTail u r = (∑ k ∈ Finset.Ico r K, u k) + natTail u K := by
  have hs := (summable_natTail hu r).sum_add_tsum_nat_add (K - r)
  rw [Finset.sum_Ico_eq_sum_range]
  unfold natTail
  rw [← hs]
  congr 1
  apply tsum_congr
  intro j
  congr 1
  omega

/-- A shifted tail is its first term plus the tail starting at the successor. -/
theorem natTail_eq_head_add {u : ℕ → ℝ} (hu : Summable u) (r : ℕ) :
    natTail u r = u r + natTail u (r + 1) := by
  rw [natTail_eq_sum_Ico_add_natTail hu (show r ≤ r + 1 by omega)]
  simp

/-- Infinite version of the standard negative-power tail bound. -/
theorem natTail_rpow_neg_add_one_le {s : ℝ} (hs : 0 < s) {r : ℕ} (hr : 1 ≤ r) :
    natTail (fun k : ℕ => (k : ℝ) ^ (-s - 1)) r ≤ (1 + 1 / s) * (r : ℝ) ^ (-s) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsummable : Summable (fun k : ℕ => (k : ℝ) ^ (-s - 1)) := by
    apply Real.summable_nat_rpow.2
    linarith
  have htail : natTail (fun k : ℕ => (k : ℝ) ^ (-s - 1)) (r + 1) ≤
      (r : ℝ) ^ (-s) / s := by
    unfold natTail
    apply Real.tsum_le_of_sum_range_le
    · intro j
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · intro N
      have heq : ∀ N : ℕ, (∑ j ∈ Finset.range N, ((r + 1 + j : ℕ) : ℝ) ^ (-s - 1)) =
          ∑ q ∈ Finset.Ioc r (r + N), (q : ℝ) ^ (-s - 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
            rw [Finset.sum_range_succ, ih, show r + (N + 1) = r + N + 1 by omega,
              Finset.sum_Ioc_succ_top (by omega : r ≤ r + N)]
            congr 1
            push_cast
            ring_nf
      rw [heq]
      exact sum_Ioc_rpow_neg_le hs hr (r + N)
  rw [natTail_eq_head_add hsummable r]
  have hfirst : (r : ℝ) ^ (-s - 1) ≤ (r : ℝ) ^ (-s) := by
    rw [Real.rpow_sub_one hr0.ne']
    have hp : 0 < (r : ℝ) ^ (-s) := Real.rpow_pos_of_pos hr0 _
    apply (div_le_iff₀ hr0).2
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have hspos : 0 < (r : ℝ) ^ (-s) := Real.rpow_pos_of_pos hr0 _
  calc
    (r : ℝ) ^ (-s - 1) + natTail (fun k : ℕ => (k : ℝ) ^ (-s - 1)) (r + 1)
        ≤ (r : ℝ) ^ (-s) + (r : ℝ) ^ (-s) / s := add_le_add hfirst htail
    _ = (1 + 1 / s) * (r : ℝ) ^ (-s) := by ring

/-- The normalized inverse-square sum over a fixed multiplicative window. -/
theorem tendsto_nat_mul_inv_sq_tail_sub {M : ℝ} (hM : 1 < M) :
    Tendsto (fun r : ℕ => (r : ℝ) *
      (natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2) r -
        natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2) ⌊M * r⌋₊)) atTop (𝓝 (1 - 1 / M)) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hKtop : Tendsto (fun r : ℕ => ⌊M * r⌋₊) atTop atTop :=
    tendsto_nat_floor_mul_atTop M hM0
  have hKr : Tendsto (fun r : ℕ => (⌊M * r⌋₊ : ℝ) / r) atTop (𝓝 M) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hM0.le).comp tendsto_natCast_atTop_atTop
  have hrK : Tendsto (fun r : ℕ => (r : ℝ) / ⌊M * r⌋₊) atTop (𝓝 (1 / M)) := by
    have hinv := hKr.inv₀ hM0.ne'
    have hinv' : Tendsto (fun r : ℕ => ((⌊M * r⌋₊ : ℝ) / r)⁻¹) atTop
        (𝓝 (1 / M)) := by simpa only [one_div] using hinv
    apply hinv'.congr'
    filter_upwards [hKtop.eventually_gt_atTop 0, eventually_gt_atTop 0] with r hK hr
    have hK0 : (0 : ℝ) < ⌊M * r⌋₊ := by exact_mod_cast hK
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    field_simp [hK0.ne', hr0.ne']
  have hHK := tendsto_nat_mul_inv_sq_tail.comp hKtop
  have hprod := hHK.mul hrK
  rw [one_mul] at hprod
  have hsub := tendsto_nat_mul_inv_sq_tail.sub hprod
  apply hsub.congr'
  filter_upwards [hKtop.eventually_gt_atTop 0, eventually_gt_atTop 0] with r hK hr
  have hK0 : (0 : ℝ) < ⌊M * r⌋₊ := by exact_mod_cast hK
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  dsimp only [Function.comp_apply]
  rw [mul_sub]
  congr 1
  field_simp [hK0.ne', hr0.ne']

/-- The index-minus-two discrete Karamata tail limit. -/
theorem tendsto_nat_mul_natTail_inv_sq_div {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hsum : Summable (fun k : ℕ => L k / (k : ℝ))) :
    Tendsto (fun r : ℕ => (r : ℝ) * natTail (fun k : ℕ => L k / (k : ℝ) ^ 2) r /
      L r) atTop (𝓝 1) := by
  let q : ℕ → ℝ := fun k => L k / (k : ℝ) ^ 2
  let H : ℕ → ℝ := natTail (fun k : ℕ => 1 / (k : ℝ) ^ 2)
  have hq : Summable q := by
    apply Summable.of_nonneg_of_le (g := q) (f := fun k : ℕ => L k / (k : ℝ))
    · intro k
      by_cases hk : k = 0
      · simp [q, hk]
      · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le
          (sq_nonneg _)
    · intro k
      by_cases hk : k = 0
      · simp [q, hk]
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
        apply div_le_div_of_nonneg_left (hpos _ hk0).le hk0
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hk)
        nlinarith
    · exact hsum
  have hq0 : ∀ k : ℕ, 0 ≤ q k := by
    intro k
    by_cases hk : k = 0
    · simp [q, hk]
    · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le (sq_nonneg _)
  have hqtail0 : ∀ r : ℕ, 0 ≤ natTail q r := fun r => tsum_nonneg fun j => hq0 _
  have hqtailpos : ∀ r : ℕ, 0 < natTail q r := by
    intro r
    unfold natTail
    apply (summable_natTail hq r).tsum_pos (fun j => hq0 _) 1
    have hk : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hpos _ hk) (sq_pos_of_pos hk)
  have hsq : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := by simp [one_div]
  obtain ⟨C, hC, N, hPot⟩ := slow_potter_nat hLmeas (fun x hx => (hpos x hx).le) hLsv
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, 1 < M → ∀ᶠ r : ℕ in atTop,
      (1 - δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) ≤
        (r : ℝ) * natTail q r / L r ∧
      (r : ℝ) * natTail q r / L r ≤
        (1 + δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) +
          3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
    intro δ hδ M hM
    have hM0 : 0 < M := zero_lt_one.trans hM
    obtain ⟨X, hX⟩ := slow_uniform_convergence hLmeas (fun x hx => (hpos x hx).le) hLsv
      (a := (1 : ℝ)) (b := M) one_pos hM.le hδ
    have hKtop : Tendsto (fun r : ℕ => ⌊M * r⌋₊) atTop atTop :=
      tendsto_nat_floor_mul_atTop M hM0
    filter_upwards [eventually_ge_atTop (max 1 N), eventually_ge_atTop (max 1 ⌈X⌉₊),
      hKtop.eventually_ge_atTop 1] with r hr hrX hK1
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hrN : N ≤ r := (le_max_right _ _).trans hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hrX' : X ≤ r := by
      exact (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right 1 ⌈X⌉₊).trans hrX)
    have hMnonneg : 0 ≤ M * (r : ℝ) := by positivity
    have hrK : r ≤ ⌊M * r⌋₊ := by
      apply Nat.le_floor
      have hrM : (r : ℝ) ≤ M * r := by nlinarith
      exact hrM
    have hK0 : (0 : ℝ) < ⌊M * r⌋₊ := by exact_mod_cast hK1
    have hLr : 0 < L r := hpos _ hr0
    have hnear : ∀ k ∈ Finset.Ico r ⌊M * r⌋₊,
        (1 - δ) * L r / (k : ℝ) ^ 2 ≤ q k ∧
          q k ≤ (1 + δ) * L r / (k : ℝ) ^ 2 := by
      intro k hk
      have hrk : r ≤ k := (Finset.mem_Ico.1 hk).1
      have hkK : k < ⌊M * r⌋₊ := (Finset.mem_Ico.1 hk).2
      have hk0 : (0 : ℝ) < k := hr0.trans_le (by exact_mod_cast hrk)
      have hkM : (k : ℝ) / r ≤ M := by
        rw [div_le_iff₀ hr0]
        have hfl := Nat.floor_le hMnonneg
        exact (by exact_mod_cast (Nat.le_of_lt hkK) : (k : ℝ) ≤ ⌊M * r⌋₊).trans hfl
      have hk1 : (1 : ℝ) ≤ (k : ℝ) / r := by
        rw [le_div_iff₀ hr0]
        simpa using (show (r : ℝ) ≤ k by exact_mod_cast hrk)
      have hux := hX r hrX' ((k : ℝ) / r) ⟨hk1, hkM⟩
      have hkr : ((k : ℝ) / r) * r = (k : ℝ) := by field_simp [hr0.ne']
      rw [hkr] at hux
      have hb := abs_lt.1 hux
      constructor
      · have hb1 : 1 - δ < L k / L r := by linarith [hb.1]
        have hh := (lt_div_iff₀ hLr).1 hb1
        exact div_le_div_of_nonneg_right hh.le (sq_nonneg _)
      · have hb2 : L k / L r < 1 + δ := by linarith [hb.2]
        have hh := (div_lt_iff₀ hLr).1 hb2
        exact div_le_div_of_nonneg_right hh.le (sq_nonneg _)
    have hsum_near : (1 - δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊,
        1 / (k : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k ∧
        (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) ≤
          (1 + δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2) := by
      constructor
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using (hnear k hk).1
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using (hnear k hk).2
    have hQsplit := natTail_eq_sum_Ico_add_natTail hq hrK
    have hHsplit := natTail_eq_sum_Ico_add_natTail hsq hrK
    have hQnonneg : 0 ≤ natTail q ⌊M * r⌋₊ := hqtail0 _
    have hS : (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2) =
        H r - H ⌊M * r⌋₊ := by dsimp [H]; linarith
    have hfar : natTail q ⌊M * r⌋₊ ≤
        C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
          natTail (fun k : ℕ => (k : ℝ) ^ (-1 / 2 - 1 : ℝ)) ⌊M * r⌋₊ := by
      have hpoint : ∀ j : ℕ, q (⌊M * r⌋₊ + j) ≤
          C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            ((⌊M * r⌋₊ + j : ℕ) : ℝ) ^ (-1 / 2 - 1 : ℝ) := by
        intro j
        let k := ⌊M * r⌋₊ + j
        have hrk : r ≤ k := hrK.trans (Nat.le_add_right _ _)
        have hk0 : (0 : ℝ) < k := hr0.trans_le (by exact_mod_cast hrk)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) / r := by
          rw [le_div_iff₀ hr0]
          simpa using (show (r : ℝ) ≤ k by exact_mod_cast hrk)
        have hp := (hPot r hrN ((k : ℝ) / r) hk1).2
        have hkr : (r : ℝ) * ((k : ℝ) / r) = (k : ℝ) := by field_simp [hr0.ne']
        rw [hkr] at hp
        have hp' : L k ≤ C * ((k : ℝ) / r) ^ (1 / 2 : ℝ) * L r :=
          (div_le_iff₀ hLr).1 hp
        change q k ≤ C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 - 1 : ℝ)
        calc
          q k = L k / (k : ℝ) ^ 2 := rfl
          _ ≤ (C * ((k : ℝ) / r) ^ (1 / 2 : ℝ) * L r) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hp' (sq_nonneg _)
          _ = C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 - 1 : ℝ) := by
            rw [Real.div_rpow hk0.le hr0.le]
            rw [show (-1 / 2 - 1 : ℝ) = 1 / 2 + (-1) + (-1) by ring]
            rw [Real.rpow_add hk0, Real.rpow_add hk0]
            simp only [Real.rpow_neg_one]
            norm_num [Real.rpow_two]
            simp only [Real.rpow_neg hr0.le]
            field_simp [hk0.ne', hr0.ne']
      have hsmall : Summable (fun j : ℕ => q (⌊M * r⌋₊ + j)) := summable_natTail hq _
      have hpow : Summable (fun k : ℕ => (k : ℝ) ^ (-1 / 2 - 1 : ℝ)) := by
        apply Real.summable_nat_rpow.2
        norm_num
      have hbig : Summable (fun j : ℕ => C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
          ((⌊M * r⌋₊ + j : ℕ) : ℝ) ^ (-1 / 2 - 1 : ℝ)) :=
        (summable_natTail hpow _).mul_left _
      unfold natTail
      rw [← tsum_mul_left]
      exact hsmall.tsum_le_tsum hpoint hbig
    have hpow_tail := natTail_rpow_neg_add_one_le (s := (1 / 2 : ℝ))
      (show (0 : ℝ) < 1 / 2 by norm_num) hK1
    have hQK : natTail q ⌊M * r⌋₊ ≤
        3 * C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ) := by
      calc
        natTail q ⌊M * r⌋₊ ≤ C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            natTail (fun k : ℕ => (k : ℝ) ^ (-1 / 2 - 1 : ℝ)) ⌊M * r⌋₊ := hfar
        _ ≤ C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            ((1 + 1 / (1 / 2 : ℝ)) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          gcongr
          convert hpow_tail using 1 <;> norm_num
        _ = 3 * C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
            (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ) := by ring
    have hratioK : (r : ℝ) / L r * natTail q ⌊M * r⌋₊ ≤
        3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
      calc
        (r : ℝ) / L r * natTail q ⌊M * r⌋₊ ≤ (r : ℝ) / L r *
            (3 * C * L r * (r : ℝ) ^ (-1 / 2 : ℝ) *
              (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
        _ = 3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) *
            (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          have hrpow : (r : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ) = (r : ℝ) ^ (1 / 2 : ℝ) := by
            calc
              (r : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ) =
                  (r : ℝ) ^ (1 : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ) := by simp
              _ = (r : ℝ) ^ (1 + (-1 / 2 : ℝ)) := (Real.rpow_add hr0 _ _).symm
              _ = (r : ℝ) ^ (1 / 2 : ℝ) := by norm_num
          field_simp [hLr.ne']
          calc
            _ = (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ) *
                  ((r : ℝ) * (r : ℝ) ^ (-1 / 2 : ℝ)) := by ring_nf
            _ = _ := by rw [hrpow]; congr 1; rw [mul_comm (r : ℝ) M]; norm_num
    constructor
    · calc
        (1 - δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) =
            (r : ℝ) / L r * ((1 - δ) * L r *
              (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2)) := by
            rw [hS]
            field_simp [hLr.ne']
        _ ≤ (r : ℝ) / L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) := by
          exact mul_le_mul_of_nonneg_left hsum_near.1 (by positivity)
        _ ≤ (r : ℝ) * natTail q r / L r := by
          rw [hQsplit]
          have hratio0 : 0 ≤ (r : ℝ) / L r := by positivity
          have hadd : (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) ≤
              (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) + natTail q ⌊M * r⌋₊ :=
            le_add_of_nonneg_right hQnonneg
          have hmul := mul_le_mul_of_nonneg_left hadd hratio0
          convert hmul using 1; ring
    · calc
        (r : ℝ) * natTail q r / L r = (r : ℝ) / L r *
            ((∑ k ∈ Finset.Ico r ⌊M * r⌋₊, q k) + natTail q ⌊M * r⌋₊) := by
          rw [hQsplit]
          ring
        _ ≤ (r : ℝ) / L r *
            ((1 + δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2) +
              natTail q ⌊M * r⌋₊) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hsum_near.2 le_rfl) (by positivity)
        _ ≤ (r : ℝ) / L r *
            ((1 + δ) * L r * (∑ k ∈ Finset.Ico r ⌊M * r⌋₊, 1 / (k : ℝ) ^ 2)) +
              3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) *
                (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          rw [mul_add]
          exact add_le_add le_rfl hratioK
        _ = (1 + δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) +
              3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) *
                (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) := by
          rw [hS]
          field_simp [hLr.ne']
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l ≤ 0
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have hposr : 0 < (r : ℝ) * natTail q r / L r :=
        div_pos (mul_pos hr0 (hqtailpos r)) (hpos _ hr0)
      exact hl0.trans_lt hposr
    have hl0' : 0 < l := lt_of_not_ge hl0
    have hA : Tendsto (fun M : ℝ => 1 - 1 / M) atTop (𝓝 1) := by
      have hi : Tendsto (fun M : ℝ => 1 / M) atTop (𝓝 0) := by
        simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    have hev : ∀ᶠ M : ℝ in atTop, l < 1 - 1 / M ∧ 1 < M :=
      (hA.eventually (Ioi_mem_nhds hl)).and (eventually_gt_atTop 1)
    obtain ⟨M, hlM, hM⟩ := hev.exists
    have hA0 : 0 < 1 - 1 / M := by
      have hM0 : 0 < M := zero_lt_one.trans hM
      rw [sub_pos, div_lt_one hM0]
      exact hM
    let δ := (1 - 1 / M - l) / (2 * (1 - 1 / M))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hlt : l < (1 - δ) * (1 - 1 / M) := by
      have heq : (1 - δ) * (1 - 1 / M) = (1 - 1 / M + l) / 2 := by
        dsimp [δ]
        field_simp [hA0.ne']
        ring
      rw [heq]
      linarith
    have hδ1 : 0 < 1 - δ := by
      have hδlt : δ < 1 := by
        dsimp [δ]
        apply (div_lt_one (by positivity)).2
        nlinarith [hl0', hA0]
      linarith
    filter_upwards [hbound δ hδ M hM,
      (tendsto_nat_mul_inv_sq_tail_sub hM).eventually (Ioi_mem_nhds
        (show l / (1 - δ) < 1 - 1 / M by
          exact (div_lt_iff₀ hδ1).2 (by simpa [mul_comm] using hlt)))] with r hr hnear
    have hnear' : l / (1 - δ) < (r : ℝ) * (H r - H ⌊M * r⌋₊) := hnear
    have hchain : (1 - δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) ≤
        (r : ℝ) * natTail q r / L r := hr.1
    exact ((div_lt_iff₀ hδ1).1 hnear').trans_le (by simpa [mul_comm] using hchain)
  · intro u hu
    have hA : Tendsto (fun M : ℝ => 1 - 1 / M) atTop (𝓝 1) := by
      have hi : Tendsto (fun M : ℝ => 1 / M) atTop (𝓝 0) := by
        simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    have hB : Tendsto (fun M : ℝ => 3 * C * M ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (3 * C)
      simpa [neg_div] using hp
    have hAB := hA.add hB
    rw [add_zero] at hAB
    have hev : ∀ᶠ M : ℝ in atTop, 1 - 1 / M + 3 * C * M ^ (-1 / 2 : ℝ) < u ∧ 1 < M :=
      (hAB.eventually (Iio_mem_nhds hu)).and (eventually_gt_atTop 1)
    obtain ⟨M, hMu, hM⟩ := hev.exists
    have hA0 : 0 < 1 - 1 / M := by
      have hM0 : 0 < M := zero_lt_one.trans hM
      rw [sub_pos, div_lt_one hM0]
      exact hM
    let δ := (u - (1 - 1 / M + 3 * C * M ^ (-1 / 2 : ℝ))) / (2 * (1 - 1 / M))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hult : (1 + δ) * (1 - 1 / M) + 3 * C * M ^ (-1 / 2 : ℝ) < u := by
      have heq : (1 + δ) * (1 - 1 / M) + 3 * C * M ^ (-1 / 2 : ℝ) =
          (1 - 1 / M + 3 * C * M ^ (-1 / 2 : ℝ) + u) / 2 := by
        dsimp [δ]
        field_simp [hA0.ne']
        ring
      rw [heq]
      linarith
    have hFar : Tendsto (fun r : ℕ => (r : ℝ) ^ (1 / 2 : ℝ) *
        (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 (M ^ (-1 / 2 : ℝ))) := by
      have hM0 : 0 < M := zero_lt_one.trans hM
      have hKtop : Tendsto (fun r : ℕ => ⌊M * r⌋₊) atTop atTop :=
        tendsto_nat_floor_mul_atTop M hM0
      have hKr : Tendsto (fun r : ℕ => (⌊M * r⌋₊ : ℝ) / r) atTop (𝓝 M) :=
        (tendsto_nat_floor_mul_div_atTop (R := ℝ) hM0.le).comp tendsto_natCast_atTop_atTop
      have hpow := hKr.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hM0.ne')
      apply hpow.congr'
      filter_upwards [hKtop.eventually_gt_atTop 0, eventually_gt_atTop 0] with r hK hr
      have hK0 : (0 : ℝ) < ⌊M * r⌋₊ := by exact_mod_cast hK
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.div_rpow hK0.le hr0.le,
        Real.rpow_neg hK0.le, Real.rpow_neg hr0.le]
      field_simp [hK0.ne', hr0.ne', (Real.rpow_pos_of_pos hK0 _).ne',
        (Real.rpow_pos_of_pos hr0 _).ne']
    have hUpper := (tendsto_nat_mul_inv_sq_tail_sub hM).const_mul (1 + δ) |>.add
      (hFar.const_mul (3 * C))
    have hUpper' : Tendsto (fun r : ℕ =>
        (1 + δ) * ((r : ℝ) * (H r - H ⌊M * r⌋₊)) +
          3 * C * ((r : ℝ) ^ (1 / 2 : ℝ) * (⌊M * r⌋₊ : ℝ) ^ (-1 / 2 : ℝ))) atTop
        (𝓝 ((1 + δ) * (1 - 1 / M) + 3 * C * M ^ (-1 / 2 : ℝ))) := by
      simpa only [Function.comp_apply] using hUpper
    filter_upwards [hbound δ hδ M hM, hUpper'.eventually (Iio_mem_nhds hult)] with r hr hru
    exact hr.2.trans_lt hru

/-- Integrability gives summability of the weighted integer atoms. -/
theorem summable_int_atoms_norm (ν : Measure ℤ) [IsFiniteMeasure ν] {f : ℤ → ℝ}
    (hf : Integrable f ν) :
    Summable (fun z : ℤ => ν.real {z} * ‖f z‖) := by
  rw [← Measure.sum_smul_dirac ν] at hf
  exact (integrable_sum_dirac_iff (fun z => measure_ne_top ν {z})).1 hf

/-- A set integral over integers above a natural threshold as a shifted atom series. -/
theorem setIntegral_int_natTail (ν : Measure ℤ) {f : ℤ → ℝ} (N : ℕ)
    (hf : IntegrableOn f {z : ℤ | (N : ℤ) ≤ z} ν) :
    (∫ z in {z : ℤ | (N : ℤ) ≤ z}, f z ∂ν) =
      natTail (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} * f n) N := by
  let S : Set ℤ := {z : ℤ | (N : ℤ) ≤ z}
  let e : ℕ ≃ S :=
    { toFun := fun j => ⟨(N + j : ℕ), by dsimp [S]; omega⟩
      invFun := fun z => (z.1 - N).natAbs
      left_inv := by
        intro j
        dsimp [S]
        omega
      right_inv := by
        intro z
        apply Subtype.ext
        have hz : (N : ℤ) ≤ z.1 := z.2
        change ((N : ℤ) + (((z.1 - N).natAbs : ℕ) : ℤ)) = z.1
        rw [Int.natAbs_of_nonneg (by omega)]
        omega }
  have h := setIntegral_countable f (Set.to_countable S) hf
  change (∫ z in S, f z ∂ν) = _
  rw [h]
  have he := e.tsum_eq (fun z : S => ν.real {(z : ℤ)} • f z)
  apply he.symm.trans
  unfold natTail
  apply tsum_congr
  intro j
  simp [e, smul_eq_mul, mul_comm]

/-- The local model is negligible compared with its integrated tail. -/
theorem tendsto_local_div_integratedTail {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hsum : Summable (fun k : ℕ => L k / (k : ℝ))) :
    Tendsto (fun r : ℕ => L r / natTail (fun k : ℕ => L k / (k : ℝ)) r)
      atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun k => L k / (k : ℝ)
  have hq0 : ∀ k : ℕ, 0 ≤ q k := by
    intro k
    by_cases hk : k = 0
    · simp [q, hk]
    · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le
        (Nat.cast_nonneg _)
  have hDtop : Tendsto (fun r : ℕ => natTail q r / L r) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    let M := Real.exp (2 * (B + |B| + 2))
    have hM : 1 < M := by
      have harg : 0 < 2 * (B + |B| + 2) := by
        have habs := abs_nonneg B
        have habsneg := neg_abs_le B
        nlinarith
      have hexp : Real.exp 0 < Real.exp (2 * (B + |B| + 2)) := Real.exp_lt_exp.2 harg
      dsimp [M]
      simpa using hexp
    have hM0 : 0 < M := zero_lt_one.trans hM
    obtain ⟨X, hX⟩ := slow_uniform_convergence hLmeas (fun x hx => (hpos x hx).le) hLsv
      (a := (1 : ℝ)) (b := M + 1) one_pos (by linarith)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [eventually_ge_atTop (max 1 ⌈X⌉₊)] with r hr
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hrX : X ≤ (r : ℝ) := by
      exact (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right 1 ⌈X⌉₊).trans hr)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    let K := ⌊M * r⌋₊
    have hMnonneg : 0 ≤ M * (r : ℝ) := by positivity
    have hrK : r ≤ K := by
      change r ≤ ⌊M * r⌋₊
      apply Nat.le_floor
      nlinarith
    have hLr : 0 < L r := hpos _ hr0
    have hnear : ∀ k ∈ Finset.Ico (r + 1) (K + 1), (1 / 2 : ℝ) * L r / (k : ℝ) ≤ q k := by
      intro k hk
      have hrk : r + 1 ≤ k := (Finset.mem_Ico.1 hk).1
      have hkK : k < K + 1 := (Finset.mem_Ico.1 hk).2
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos r) hrk)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) / r := by
        rw [le_div_iff₀ hr0]
        have : (r : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_succ_le hrk)
        simpa using this
      have hkM : (k : ℝ) / r ≤ M + 1 := by
        rw [div_le_iff₀ hr0]
        have hk' : (k : ℝ) ≤ M * r := by
          exact (by exact_mod_cast (Nat.le_of_lt_succ hkK) : (k : ℝ) ≤ K).trans
            (Nat.floor_le hMnonneg)
        nlinarith
      have hu := hX r hrX ((k : ℝ) / r) ⟨hk1, hkM⟩
      have hkr : ((k : ℝ) / r) * r = (k : ℝ) := by field_simp [hr0.ne']
      rw [hkr] at hu
      have hu' : 1 / 2 < L k / L r := by
        have hb := abs_lt.1 hu
        linarith [hb.1]
      exact div_le_div_of_nonneg_right ((lt_div_iff₀ hLr).1 hu').le (Nat.cast_nonneg _)
    have hsplit := natTail_eq_sum_Ico_add_natTail hsum (r := r + 1) (K := K + 1) (by omega)
    have hhead := natTail_eq_head_add hsum r
    change natTail q (r + 1) = _ at hsplit
    change natTail q r = _ at hhead
    have htail0 : 0 ≤ natTail q (K + 1) := tsum_nonneg fun j => hq0 _
    have hwindow : (1 / 2 : ℝ) * (harmonic K - harmonic r) ≤ natTail q r / L r := by
      have hsum_near : (1 / 2 : ℝ) * L r * (∑ k ∈ Finset.Ico (r + 1) (K + 1),
          (1 : ℝ) / k) ≤ ∑ k ∈ Finset.Ico (r + 1) (K + 1), q k := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using hnear k hk
      have hharm : (∑ k ∈ Finset.Ico (r + 1) (K + 1), (1 : ℝ) / k) =
          harmonic K - harmonic r := by
        rw [harmonic, harmonic]
        push_cast
        rw [← Finset.sum_range_add_sum_Ico (fun x : ℕ => ((x : ℝ) + 1)⁻¹) hrK]
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        rw [add_sub_cancel_left]
        rw [show K + 1 - (r + 1) = K - r by omega]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [one_div]
        congr 1
        push_cast
        ring
      rw [← hharm]
      calc
        (1 / 2 : ℝ) * (∑ k ∈ Finset.Ico (r + 1) (K + 1), (1 : ℝ) / k) =
            ((1 / 2 : ℝ) * L r * (∑ k ∈ Finset.Ico (r + 1) (K + 1),
              (1 : ℝ) / k)) / L r := by field_simp [hLr.ne']
        _ ≤ (∑ k ∈ Finset.Ico (r + 1) (K + 1), q k) / L r :=
          div_le_div_of_nonneg_right hsum_near hLr.le
        _ ≤ natTail q r / L r := by
          apply div_le_div_of_nonneg_right _ hLr.le
          calc
            (∑ k ∈ Finset.Ico (r + 1) (K + 1), q k) ≤ natTail q (r + 1) := by
              rw [hsplit]
              exact le_add_of_nonneg_right htail0
            _ ≤ natTail q r := by
              rw [hhead]
              exact le_add_of_nonneg_left (hq0 r)
    have hlog : Real.log M - 1 < harmonic K - harmonic r := by
      have hlow := log_add_one_le_harmonic K
      have hupp := harmonic_le_one_add_log r
      have hfloor := Nat.lt_floor_add_one (M * (r : ℝ))
      have hlogprod : Real.log (M * r) = Real.log M + Real.log r := by
        rw [Real.log_mul hM0.ne' hr0.ne']
      have hKM : Real.log (M * r) < Real.log (K + 1) := by
        apply Real.log_lt_log (by positivity)
        exact_mod_cast hfloor
      rw [hlogprod] at hKM
      push_cast at hlow hupp
      linarith
    have hbound : (1 / 2 : ℝ) * (Real.log M - 1) ≤
        (1 / 2 : ℝ) * (harmonic K - harmonic r) :=
      mul_le_mul_of_nonneg_left hlog.le (by norm_num)
    have h := hbound.trans hwindow
    dsimp [M] at h
    rw [Real.log_exp] at h
    linarith [abs_nonneg B, neg_abs_le B]
  have hDpos : ∀ᶠ r : ℕ in atTop, 0 < natTail q r / L r := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    apply div_pos _ (hpos _ hr0)
    unfold natTail
    apply (summable_natTail hsum r).tsum_pos (fun j => hq0 _) 1
    have hk : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hpos _ hk) hk
  have hinv := tendsto_inv_atTop_zero.comp hDtop
  apply hinv.congr'
  filter_upwards [hDpos] with r hr
  change (natTail q r / L r)⁻¹ = L r / natTail q r
  field_simp [hr.ne']

end BGW.StableTrees.IndexOne.ArmendarizLoulakisAux
