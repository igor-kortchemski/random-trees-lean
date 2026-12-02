/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.OneLargeJump.LocalBigJumpAux
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Atom and window estimates for local large deviations
-/

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
open BGW.Analysis.RegularVariation

noncomputable section

private theorem window_index_bounds (γ : ℝ) {x : ℝ} (hx : 2 * (|γ| + 1) ≤ x) :
    let k := (⌊x - γ⌋ + 1 : ℤ).toNat
    (k : ℤ) = ⌊x - γ⌋ + 1 ∧ x / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * x := by
  intro k
  have hlo := Int.lt_floor_add_one (x - γ)
  have hhi := Int.floor_le (x - γ)
  have hk : 0 ≤ (⌊x - γ⌋ + 1 : ℤ) := by
    exact_mod_cast (show 0 ≤ ((⌊x - γ⌋ + 1 : ℤ) : ℝ) by
      push_cast
      linarith [le_abs_self γ, abs_nonneg γ])
  have he : (k : ℤ) = ⌊x - γ⌋ + 1 := Int.toNat_of_nonneg hk
  have he' : (k : ℝ) = (⌊x - γ⌋ : ℝ) + 1 := by exact_mod_cast he
  exact ⟨he, by linarith [le_abs_self γ], by linarith [neg_abs_le γ, abs_nonneg γ]⟩

private theorem atom_bounds (ν : Measure ℤ) {s : ℝ} {L : ℝ → ℝ}
    (hL : ∀ x : ℝ, 0 < x → 0 < L x)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧
      (1 / 2 : ℝ) * (L k / (k : ℝ) ^ s) ≤ ν.real {(k : ℤ)} ∧
      ν.real {(k : ℤ)} ≤ 2 * (L k / (k : ℝ) ^ s) := by
  filter_upwards [eventually_gt_atTop 0,
    hlocal.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2))] with k hk he
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb : 0 < L k / (k : ℝ) ^ s := div_pos (hL _ hk') (Real.rpow_pos_of_pos hk' _)
  exact ⟨hk, (le_div_iff₀ hb).mp he.1.le, (div_le_iff₀ hb).mp he.2.le⟩

private theorem atom_power_transfer (ν : Measure ℤ) {s q : ℝ} {L : ℝ → ℝ}
    (hL : ∀ x : ℝ, 0 < x → 0 < L x)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ) * ((k : ℝ) ^ (q - s) * L k) ≤ (k : ℝ) ^ q * ν.real {(k : ℤ)} ∧
      (k : ℝ) ^ q * ν.real {(k : ℤ)} ≤ 2 * ((k : ℝ) ^ (q - s) * L k) := by
  filter_upwards [atom_bounds ν hL hlocal] with k hk
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk.1
  have he : (k : ℝ) ^ q * (L k / (k : ℝ) ^ s) = (k : ℝ) ^ (q - s) * L k := by
    rw [Real.rpow_sub hk']
    ring
  constructor
  · simpa only [mul_left_comm ((k : ℝ) ^ q), he] using
      mul_le_mul_of_nonneg_left hk.2.1 (Real.rpow_nonneg hk'.le q)
  · simpa only [mul_left_comm ((k : ℝ) ^ q), he] using
      mul_le_mul_of_nonneg_left hk.2.2 (Real.rpow_nonneg hk'.le q)

private theorem integrable_positive_rpow_of_local (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {s p : ℝ} {L : ℝ → ℝ} (hp : 0 < p) (hps : p + 1 < s)
    (hL : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1)) :
    Integrable (fun z : ℤ => (max (z : ℝ) 0) ^ p) ν := by
  let r := (1 + s - p) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hgap : 0 < s - (p + r) := by dsimp [r]; linarith
  have hl := (SlowVariation.slow_rpow_neg_mul_tendsto_zero hmeas
    (fun x hx => (hL x hx).le) hslow hgap).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => 2 * ((k : ℝ) ^ (p + r - s) * L k)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def, mul_zero] using hl.const_mul (2 : ℝ)
  have hnat : Summable (fun k : ℕ => ν.real {(k : ℤ)} * (max (k : ℝ) 0) ^ p) := by
    apply (Real.summable_nat_rpow.mpr (show -r < -1 by linarith)).of_norm_bounded_eventually_nat
    filter_upwards [atom_power_transfer ν (q := p + r) hL hlocal,
      hlim.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with k he hb hk
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [max_eq_left hk'.le, Real.norm_of_nonneg (by positivity), Real.rpow_neg hk'.le]
    rw [← mul_one ((k : ℝ) ^ r)⁻¹, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hk' r)]
    rw [← mul_assoc, mul_comm ((k : ℝ) ^ r) (ν.real _), mul_assoc, ← Real.rpow_add hk']
    simpa only [mul_comm, add_comm p r] using he.2.trans hb
  have hneg : Summable (fun k : ℕ => ν.real {(-(k : ℤ))} * (max (-(k : ℝ)) 0) ^ p) := by
    apply (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr
    intro k
    rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg k)), Real.zero_rpow hp.ne', mul_zero]
  have hint : Summable (fun z : ℤ => ν.real {z} * (max (z : ℝ) 0) ^ p) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro hnat hneg
  have hi : IntegrableOn (fun z : ℤ => (max (z : ℝ) 0) ^ p) (⋃ z : ℤ, {z}) ν := by
    apply integrableOn_iUnion_of_summable_integral_norm (s := fun z : ℤ => {z})
    · intro z
      simp
    · convert hint using 1
      ext z
      simp only [integral_singleton, measureReal_def, smul_eq_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  rw [show (⋃ z : ℤ, {z}) = Set.univ by ext; simp, integrableOn_univ] at hi
  exact hi

private theorem atom_comparison (ν : Measure ℤ) {s : ℝ} {L : ℝ → ℝ} (hs : 1 ≤ s)
    (hL : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1))
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ K > 0, ∃ N : ℕ, ∀ z w : ℕ, N ≤ z → N ≤ w → (w : ℝ) ≤ D * z →
      ν.real {(z : ℤ)} ≤ K * ν.real {(w : ℤ)} := by
  obtain ⟨C, hC, N₁, hP⟩ := SlowVariation.slow_potter_nat hmeas
    (fun x hx => (hL x hx).le) hslow (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₂, hB⟩ := eventually_atTop.mp (atom_bounds ν hL hlocal)
  refine ⟨4 * C * D ^ (s + 1), by positivity, max N₁ N₂, ?_⟩
  intro z w hz hw hDzw
  obtain ⟨hz0, -, hza⟩ := hB z ((le_max_right _ _).trans hz)
  obtain ⟨hw0, hwa, -⟩ := hB w ((le_max_right _ _).trans hw)
  have hzR : 0 < (z : ℝ) := Nat.cast_pos.mpr hz0
  have hwR : 0 < (w : ℝ) := Nat.cast_pos.mpr hw0
  have hzP := Real.rpow_pos_of_pos hzR s
  have hwP := Real.rpow_pos_of_pos hwR s
  have hcomp : L z / (z : ℝ) ^ s ≤ C * D ^ (s + 1) * (L w / (w : ℝ) ^ s) := by
    by_cases hzw : z ≤ w
    · let t := (w : ℝ) / z
      have ht : 1 ≤ t := (le_div_iff₀ hzR).mpr (by
        rw [one_mul]
        exact_mod_cast hzw)
      have htD : t ≤ D := (div_le_iff₀ hzR).mpr hDzw
      have htpos : 0 < t := zero_lt_one.trans_le ht
      have he : (z : ℝ) * t = w := by dsimp [t]; field_simp
      have hl := (hP z ((le_max_left _ _).trans hz) t ht).1
      rw [he, Real.rpow_neg htpos.le, Real.rpow_one] at hl
      have hLz : L z ≤ C * t * L w := by
        have hc : 0 < C := zero_lt_one.trans hC
        have h := (le_div_iff₀ (hL _ hzR)).mp hl
        field_simp at h
        nlinarith
      have hp : (w : ℝ) ^ s = (z : ℝ) ^ s * t ^ s := by
        rw [← Real.mul_rpow hzR.le htpos.le, he]
      have htp := Real.rpow_le_rpow htpos.le htD (by linarith : 0 ≤ s + 1)
      rw [Real.rpow_add htpos, Real.rpow_one] at htp
      apply (div_le_iff₀ hzP).mpr
      rw [hp, show C * D ^ (s + 1) * (L w / ((z : ℝ) ^ s * t ^ s)) * (z : ℝ) ^ s =
          C * D ^ (s + 1) * L w / t ^ s by
        field_simp [(Real.rpow_pos_of_pos htpos s).ne']]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos htpos s)).mpr
      calc
        _ ≤ (C * t * L w) * t ^ s :=
          mul_le_mul_of_nonneg_right hLz (Real.rpow_nonneg htpos.le _)
        _ = (C * L w) * (t ^ s * t) := by ring
        _ ≤ _ := by
          have hmul := mul_nonneg (zero_lt_one.trans hC).le (hL _ hwR).le
          convert mul_le_mul_of_nonneg_left htp hmul using 1
          ring
    · let t := (z : ℝ) / w
      have ht : 1 ≤ t := (le_div_iff₀ hwR).mpr (by
        rw [one_mul]
        exact_mod_cast le_of_not_ge hzw)
      have htpos : 0 < t := zero_lt_one.trans_le ht
      have he : (w : ℝ) * t = z := by dsimp [t]; field_simp
      have hl := (hP w ((le_max_left _ _).trans hw) t ht).2
      rw [he, Real.rpow_one] at hl
      have hLz : L z ≤ C * t * L w := (div_le_iff₀ (hL _ hwR)).mp hl
      have htP : t ≤ t ^ s := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht hs
      have hp : (z : ℝ) ^ s = (w : ℝ) ^ s * t ^ s := by
        rw [← Real.mul_rpow hwR.le htpos.le, he]
      have h₁ : L z / (z : ℝ) ^ s ≤ C * (L w / (w : ℝ) ^ s) := by
        apply (div_le_iff₀ hzP).mpr
        rw [hp, show C * (L w / (w : ℝ) ^ s) * ((w : ℝ) ^ s * t ^ s) =
          C * L w * t ^ s by field_simp]
        exact hLz.trans (by
          have hmul := mul_nonneg (zero_lt_one.trans hC).le (hL _ hwR).le
          convert mul_le_mul_of_nonneg_left htP hmul using 1
          ring)
      exact h₁.trans (by
        have hD1 := Real.one_le_rpow hD (show 0 ≤ s + 1 by linarith)
        have hc : 0 ≤ C := by linarith
        have hwl : 0 ≤ L w / (w : ℝ) ^ s := (div_pos (hL _ hwR) hwP).le
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1 hc) hwl])
  calc
    _ ≤ 2 * (L z / (z : ℝ) ^ s) := hza
    _ ≤ 2 * (C * D ^ (s + 1) * (L w / (w : ℝ) ^ s)) := by gcongr
    _ = (4 * C * D ^ (s + 1)) * ((1 / 2) * (L w / (w : ℝ) ^ s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwa (by positivity)

private theorem window_power_lower (γ : ℝ)
    {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hθ : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L)
    (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1))
    (hwindow : ∀ x : ℝ, (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {(⌊x - γ⌋ + 1 : ℤ)})
    {q : ℝ} (hq : 1 + θ < q) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, B ≤ x ^ q *
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) := by
  have hq0 : 0 ≤ q := by linarith [hθ]
  have hmodel := (SlowVariation.slow_rpow_mul_tendsto_atTop hmeas
    (fun x hx => (hpos x hx).le) hslow (sub_pos.mpr hq)).comp
      tendsto_natCast_atTop_atTop
  have hB : ∀ᶠ k : ℕ in atTop, B * (2 : ℝ) ^ q ≤ (k : ℝ) ^ q * ν.real {(k : ℤ)} :=
    ((hmodel.const_mul_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).eventually_ge_atTop _).mp
      ((atom_power_transfer ν (q := q) hpos hlocal).mono fun _ h₁ h₂ =>
        h₂.trans h₁.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  filter_upwards [eventually_ge_atTop (max (2 * (|γ| + 1)) (2 * (N : ℝ)))] with x hx
  let k := (⌊x - γ⌋ + 1 : ℤ).toNat
  obtain ⟨hcast, hlo, hhi⟩ := window_index_bounds γ ((le_max_left _ _).trans hx)
  have hNk : N ≤ k := by
    have h : 2 * (N : ℝ) ≤ x := (le_max_right _ _).trans hx
    exact_mod_cast (show (N : ℝ) ≤ k by linarith)
  rw [hwindow, ← hcast]
  have hx0 : 0 ≤ x := by linarith [(le_max_left _ _).trans hx, abs_nonneg γ]
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg k) hhi hq0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0] at hpow
  have hprod := (hN k hNk).trans (mul_le_mul_of_nonneg_right hpow measureReal_nonneg)
  rw [mul_comm B ((2 : ℝ) ^ q), mul_assoc] at hprod
  exact le_of_mul_le_mul_left hprod (Real.rpow_pos_of_pos (by norm_num) q)

private theorem window_comparison (γ δ : ℝ)
    {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hθ : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L)
    (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1))
    (hwindow : ∀ x : ℝ, (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {(⌊x - γ⌋ + 1 : ℤ)})
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K > 0, ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, δ * x - 1 ≤ u →
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc u (u + 1)) ≤
        K * (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) := by
  obtain ⟨K, hK, N, hN⟩ := atom_comparison ν (by linarith [hθ])
    hpos hmeas hslow hlocal (8 / δ) (by
      exact (le_div_iff₀ hδ).mpr (by linarith))
  let B := max (2 * (|γ| + 1)) (2 * (N : ℝ) + 1)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * B / δ)] with x hx u hu
  have hxδ : 2 * B ≤ δ * x := by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hx
  have hB : 1 ≤ B := by linarith [le_max_right (2 * (|γ| + 1)) (2 * (N : ℝ) + 1)]
  have hx0 : 0 ≤ x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le h.le]
  have hxx : B ≤ x := by linarith [mul_le_of_le_one_left hx0 hδ1]
  have huu : B ≤ u := by linarith
  let z := (⌊u - γ⌋ + 1 : ℤ).toNat
  let w := (⌊x - γ⌋ + 1 : ℤ).toNat
  obtain ⟨hz, hzlo, _⟩ := window_index_bounds γ ((le_max_left _ _).trans huu)
  obtain ⟨hw, hwlo, hwhi⟩ := window_index_bounds γ ((le_max_left _ _).trans hxx)
  have hBN : 2 * (N : ℝ) + 1 ≤ B := le_max_right _ _
  have hNz : N ≤ z := by exact_mod_cast (show (N : ℝ) ≤ z by linarith)
  have hNw : N ≤ w := by exact_mod_cast (show (N : ℝ) ≤ w by linarith)
  have hwz : (w : ℝ) ≤ (8 / δ) * z := by
    have hδz : δ * x ≤ 4 * (z : ℝ) := by linarith
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hδ).mpr (by nlinarith [mul_le_mul_of_nonneg_right hwhi hδ.le])
  rw [hwindow, hwindow, ← hz, ← hw]
  exact hN z w hNz hNw hwz

/-- The strict right tail is at most a constant times the endpoint times its one-step
window mass, which is the normalization needed for the local small-maximum bound. -/
private theorem tail_le_mul_window (ν : Measure ℤ) (γ : ℝ) {θ : ℝ} {L : ℝ → ℝ}
    (hθ : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L)
    (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1))
    (hwindow : ∀ x : ℝ, (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {(⌊x - γ⌋ + 1 : ℤ)}) :
    ∃ K > 0, ∀ᶠ x : ℝ in atTop,
      ν.real {z : ℤ | x < (z : ℝ)} ≤ K * (x *
        (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1))) := by
  have hθ0 : 0 < θ := by linarith
  let K : ℝ := 8 * (2 : ℝ) ^ (1 + θ) / θ
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (atom_bounds ν hpos hlocal)
  obtain ⟨X, hX⟩ := SlowVariation.slow_uniform_convergence hmeas
    (fun x hx => (hpos x hx).le) hslow (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hU := (tendsto_tail_ratio_real hθ hpos hmeas hslow hlocal).eventually_le_const
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (|γ| + 1)), eventually_ge_atTop X,
    eventually_ge_atTop (2 * (N : ℝ)), hU] with x hx hXx hNx hUx
  have hx0 : 0 < x := by linarith [abs_nonneg γ]
  let k := (⌊x - γ⌋ + 1 : ℤ).toNat
  obtain ⟨hcast, hlo, hhi⟩ := window_index_bounds γ hx
  have hNk : N ≤ k := by exact_mod_cast (show (N : ℝ) ≤ k by linarith)
  have hk0 : 0 < (k : ℝ) := by linarith
  have hr : (k : ℝ) / x ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨(le_div_iff₀ hx0).mpr (by linarith), (div_le_iff₀ hx0).mpr hhi⟩
  have he := hX x hXx ((k : ℝ) / x) hr
  rw [div_mul_cancel₀ _ hx0.ne'] at he
  have hLk : (1 / 2 : ℝ) * L x ≤ L k := by
    have hratio : (1 / 2 : ℝ) ≤ L k / L x := by linarith [(abs_lt.mp he).1]
    exact (le_div_iff₀ (hpos x hx0)).mp hratio
  have hxpow : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  have hkpow : 0 < (k : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hk0 _
  have hpow : (k : ℝ) ^ (1 + θ) ≤ (2 * x) ^ (1 + θ) :=
    Real.rpow_le_rpow hk0.le hhi (by linarith)
  have ha : (1 / 4 : ℝ) * (L x / (2 * x) ^ (1 + θ)) ≤ ν.real {(k : ℤ)} := by
    refine (?_ : (1 / 4 : ℝ) * (L x / (2 * x) ^ (1 + θ)) ≤
      (1 / 2 : ℝ) * (L k / (k : ℝ) ^ (1 + θ))).trans (hN k hNk).2.1
    have h₁ := div_le_div_of_nonneg_left (hpos x hx0).le hkpow hpow
    have h₂ := div_le_div_of_nonneg_right hLk hkpow.le
    rw [mul_div_assoc] at h₂
    linarith
  rw [hwindow, ← hcast]
  calc
    _ ≤ 2 * (L x / (θ * x ^ θ)) :=
      (div_le_iff₀ (div_pos (hpos x hx0) (mul_pos hθ0 hxpow))).mp hUx
    _ = K * (x * ((1 / 4 : ℝ) * (L x / (2 * x) ^ (1 + θ)))) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le,
        Real.rpow_add hx0 1 θ, Real.rpow_one]
      dsimp [K]
      field_simp [hθ0.ne', hxpow.ne', hx0.ne', (Real.rpow_pos_of_pos two_pos _).ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hx0.le) hK.le

end

end BGW.Probability.OneLargeJump
