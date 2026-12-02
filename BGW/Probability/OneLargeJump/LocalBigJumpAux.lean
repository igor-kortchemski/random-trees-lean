/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Filter.Defs
public import BGW.Analysis.RegularVariation.SlowVariation
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Atom-to-tail regular variation

Integral and Potter estimates turn a regularly varying atom model into a regularly varying
integer measure tail. The main supporting interface is `tail_isRegVaryAtTop_aux`.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal Asymptotics
open BGW.Analysis.RegularVariation

noncomputable section

private theorem rpow_tail_upper {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    (∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ (-1 - s)) ≤ ((n : ℝ) ^ (-s)) / s := by
  let f : ℝ → ℝ := fun x => x ^ (-1 - s)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hexp : -1 - s < -1 := by linarith
  have hsum : Summable (fun j : ℕ => (j : ℝ) ^ (-1 - s)) :=
    Real.summable_nat_rpow.mpr hexp
  have hanti (r : ℝ) (hr : 0 < r) : AntitoneOn f (Ici r) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -1 - s ≤ 0)).mono
    intro x hx
    exact hr.trans_le hx
  have hnn (r : ℝ) (hr : 0 < r) : ∀ x ∈ Ioi r, 0 ≤ f x := by
    intro x hx
    exact Real.rpow_nonneg (hr.trans hx).le _
  have hupper := AntitoneOn.tsum_comp_add_le_integral n
    (hanti n hnR) (integrableOn_Ioi_rpow_of_lt hexp hnR) (hnn n hnR)
  have hi : ∫ x in Ioi (n : ℝ), f x = (n : ℝ) ^ (-s) / s := by
    rw [integral_Ioi_rpow_of_lt hexp hnR]
    rw [show -1 - s + 1 = -s by ring]
    field_simp
  dsimp [f] at hupper
  rw [hi] at hupper
  exact hupper

private theorem rpow_tail_lower {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) + 1) ^ (-s)) / s ≤
      ∑' j : ℕ, ((j + (n + 1) : ℕ) : ℝ) ^ (-1 - s) := by
  let f : ℝ → ℝ := fun x => x ^ (-1 - s)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hexp : -1 - s < -1 := by linarith
  have hsum : Summable (fun j : ℕ => (j : ℝ) ^ (-1 - s)) :=
    Real.summable_nat_rpow.mpr hexp
  have hanti (r : ℝ) (hr : 0 < r) : AntitoneOn f (Ici r) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -1 - s ≤ 0)).mono
    intro x hx
    exact hr.trans_le hx
  have hnn (r : ℝ) (hr : 0 < r) : ∀ x ∈ Ioi r, 0 ≤ f x := by
    intro x hx
    exact Real.rpow_nonneg (hr.trans hx).le _
  have hlower := AntitoneOn.integral_le_tsum_comp_add (f := f) (n + 1)
    (hanti ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.zero_lt_succ n))
    hsum (hnn ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.zero_lt_succ n))
  have hi : ∫ x in Ioi ((n : ℝ) + 1), f x = ((n : ℝ) + 1) ^ (-s) / s := by
    rw [integral_Ioi_rpow_of_lt hexp (by linarith)]
    rw [show -1 - s + 1 = -s by ring]
    field_simp
  dsimp [f] at hlower
  simp only [Nat.cast_add, Nat.cast_one] at hlower
  rw [hi] at hlower
  simpa only [Nat.cast_add, Nat.cast_one] using hlower

private theorem slow_exp_potter {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hL : SlowlyVarying L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : ℝ, 1 ≤ x →
      Real.exp (-δ) * x ^ (-δ) ≤ L (n * x) / L n ∧
        L (n * x) / L n ≤ Real.exp δ * x ^ δ := by
  obtain ⟨T, _, hp, hT⟩ := BGW.Analysis.RegularVariation.SlowVariation.slow_log_potter
    hmeas (fun x hx => (hpos x hx).le) hL hδ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp T)
  refine ⟨N, fun n hn x hx => ?_⟩
  have hnT : Real.exp T ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hn0 : 0 < (n : ℝ) := (Real.exp_pos T).trans_le hnT
  have hx0 : 0 < x := by linarith
  have ht : T ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 hnT
  have hu : 0 ≤ Real.log x := Real.log_nonneg hx
  have hposn : 0 < L n := hpos n hn0
  have hposnx : 0 < L (n * x) := hpos _ (mul_pos hn0 hx0)
  have hh := hT (Real.log n) ht (Real.log x) hu
  simp only [Real.exp_add, Real.exp_log hn0, Real.exp_log hx0] at hh
  have heq : L (n * x) / L n = Real.exp (Real.log (L (n * x)) - Real.log (L n)) := by
    rw [Real.exp_sub, Real.exp_log hposnx, Real.exp_log hposn]
  rw [heq]
  constructor
  · have hlow := Real.exp_le_exp.2 (abs_le.1 hh).1
    calc
      Real.exp (-δ) * x ^ (-δ) = Real.exp (-δ * (Real.log x + 1)) := by
        rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (-(δ * (Real.log x + 1))) := by congr 1; ring
      _ ≤ Real.exp (Real.log (L (n * x)) - Real.log (L n)) := hlow
  · have hhigh := Real.exp_le_exp.2 (abs_le.1 hh).2
    calc
      Real.exp (Real.log (L (n * x)) - Real.log (L n)) ≤
          Real.exp (δ * (Real.log x + 1)) := hhigh
      _ = Real.exp δ * x ^ δ := by
        rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
        congr 1
        ring

private theorem summable_atoms {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hone : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)) :
    Summable (fun k : ℕ => ν.real {(k : ℤ)}) := by
  let η := (1 + θ) / 2
  have hη : 1 < η := by dsimp [η]; linarith [hone]
  have hηθ : η < 1 + θ := by dsimp [η]; linarith [hone]
  have hslow := (BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
    hmeas (fun x hx => (hpos x hx).le) hslow
    (show 0 < 1 + θ - η by linarith)).comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun k : ℕ => (k : ℝ) ^ η * ν.real {(k : ℤ)})
      atTop (𝓝 0) := by
    have h := hlocal.mul hslow
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hL : 0 < L k := hpos k hkR
    have hp : 0 < (k : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hkR _
    have hpe : (k : ℝ) ^ η = (k : ℝ) ^ (1 + θ) * (k : ℝ) ^ (η - (1 + θ)) := by
      rw [← Real.rpow_add hkR]
      congr 1
      ring
    simp only [Function.comp_apply]
    calc
      ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ (1 + θ)) *
          ((k : ℝ) ^ (-(1 + θ - η)) * L k) =
          ν.real {(k : ℤ)} * ((k : ℝ) ^ (1 + θ) * (k : ℝ) ^ (η - (1 + θ))) := by
        rw [neg_sub]
        field_simp
      _ = (k : ℝ) ^ η * ν.real {(k : ℤ)} := by rw [← hpe]; ring
  have hbound : ∀ᶠ k : ℕ in atTop, ν.real {(k : ℤ)} ≤ (k : ℝ) ^ (-η) := by
    have he := hprod.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [he, eventually_gt_atTop 0] with k hk hk0
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hp : 0 < (k : ℝ) ^ η := Real.rpow_pos_of_pos hkR _
    have hk' : ν.real {(k : ℤ)} < 1 / (k : ℝ) ^ η :=
      (lt_div_iff₀ hp).mpr (by simpa only [mul_comm] using hk)
    calc
      ν.real {(k : ℤ)} ≤ 1 / (k : ℝ) ^ η := hk'.le
      _ = (k : ℝ) ^ (-η) := by rw [Real.rpow_neg hkR.le, one_div]
  apply (Real.summable_nat_rpow.mpr (show -η < -1 by linarith)).of_norm_bounded_eventually_nat
  filter_upwards [hbound] with k hk
  rwa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]

private theorem measureReal_tail_eq_tsum (ν : Measure ℤ) (n : ℕ)
    (hfin : ∀ j : ℕ, ν {((j + n + 1 : ℕ) : ℤ)} ≠ ∞) :
    ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} =
      ∑' j : ℕ, ν.real {((j + n + 1 : ℕ) : ℤ)} := by
  let s : ℕ → Set ℤ := fun j => {((j + n + 1 : ℕ) : ℤ)}
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    simp only [Function.onFun, s, Set.disjoint_singleton]
    intro heq
    apply hij
    have heq' : i + n + 1 = j + n + 1 := by exact_mod_cast heq
    omega
  have hu : ⋃ j, s j = {z : ℤ | (n : ℝ) < (z : ℝ)} := by
    ext z
    simp only [Set.mem_iUnion, s, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact_mod_cast (show (n : ℤ) < (j + n + 1 : ℕ) by omega)
    · intro hz
      have hz' : (n : ℤ) < z := by exact_mod_cast hz
      let w := z - ((n : ℤ) + 1)
      have hw : 0 ≤ w := by dsimp [w]; omega
      refine ⟨w.toNat, ?_⟩
      dsimp [w]
      rw [Int.toNat_of_nonneg hw]
      omega
  change (ν {z : ℤ | (n : ℝ) < (z : ℝ)}).toReal = _
  rw [← hu, measure_iUnion hd (fun j => measurableSet_singleton _),
    ENNReal.tsum_toReal_eq hfin]
  rfl

private theorem tail_ratio_upper {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hone : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδθ : δ < θ) :
    ∀ᶠ n : ℕ in atTop, ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} /
        (L n / (θ * (n : ℝ) ^ θ)) ≤ θ * (1 + ε) * Real.exp δ / (θ - δ) := by
  obtain ⟨Np, hp⟩ := slow_exp_potter hmeas hpos hslow hδ
  have hloc := hlocal.eventually (Iio_mem_nhds (show 1 < 1 + ε by linarith))
  obtain ⟨Nl, hl⟩ := eventually_atTop.1 hloc
  have hatom_pos : ∀ᶠ k : ℕ in atTop, 0 < ν.real {(k : ℤ)} := by
    filter_upwards [hlocal.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with k hk hk0
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hd : 0 < L k / (k : ℝ) ^ (1 + θ) :=
      div_pos (hpos k hkR) (Real.rpow_pos_of_pos hkR _)
    exact (div_pos_iff_of_pos_right hd).mp hk
  obtain ⟨Nz, hz⟩ := eventually_atTop.1 hatom_pos
  filter_upwards [eventually_ge_atTop (max (max Np Nl) (max Nz 1))] with n hn
  have hnp : Np ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnl : Nl ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnz : Nz ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn1
  have hfin : ∀ j : ℕ, ν {((j + n + 1 : ℕ) : ℤ)} ≠ ∞ := by
    intro j htop
    have hp := hz (j + n + 1) (le_trans hnz (by omega))
    rw [measureReal_def, htop] at hp
    simp at hp
  have hsum : Summable (fun j : ℕ => ν.real {((j + n + 1 : ℕ) : ℤ)}) :=
    (summable_atoms hone hpos hmeas hslow hlocal).comp_injective (add_left_injective (n + 1))
  have hpsum : Summable (fun j : ℕ => ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ - δ))) :=
    (Real.summable_nat_rpow.mpr (by have hθ := hone; linarith)).comp_injective
      (add_left_injective (n + 1))
  let F : ℝ := (1 + ε) * Real.exp δ * L n * (n : ℝ) ^ (-δ)
  have hF : 0 ≤ F := by
    dsimp [F]
    have := (hpos n hnR).le
    positivity
  have hpoint : ∀ j : ℕ, ν.real {((j + n + 1 : ℕ) : ℤ)} ≤
      F * ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ - δ)) := by
    intro j
    let k : ℕ := j + n + 1
    have hk : Nl ≤ k := le_trans hnl (by dsimp [k]; omega)
    have hnk : n ≤ k := by dsimp [k]; omega
    have hk1 : 1 ≤ k := hn1.trans hnk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk1
    have hLn : 0 < L n := hpos n hnR
    have hLk : 0 < L k := hpos k hkR
    have hpq : 0 < (k : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hkR _
    have hmodel : 0 < L k / (k : ℝ) ^ (1 + θ) := div_pos hLk hpq
    have ha := (div_lt_iff₀ hmodel).mp (hl k hk)
    have hx : 1 ≤ (k : ℝ) / n := (le_div_iff₀ hnR).mpr (by
      simpa only [one_mul] using (show (n : ℝ) ≤ k by exact_mod_cast hnk))
    have hpδ := (hp n hnp ((k : ℝ) / n) hx).2
    have hcast : (n : ℝ) * ((k : ℝ) / n) = (k : ℝ) := by field_simp
    rw [hcast] at hpδ
    have hLbound : L k ≤ Real.exp δ * ((k : ℝ) / n) ^ δ * L n := by
      have := (div_le_iff₀ hLn).mp hpδ
      convert this using 1
    have hmain : ν.real {(k : ℤ)} ≤
        (1 + ε) * (Real.exp δ * ((k : ℝ) / n) ^ δ * L n / (k : ℝ) ^ (1 + θ)) := by
      apply ha.le.trans
      have hfac : 0 ≤ (1 + ε) / (k : ℝ) ^ (1 + θ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hLbound hfac
      convert hm using 1 <;> ring
    change ν.real {(k : ℤ)} ≤ F * (k : ℝ) ^ (-1 - (θ - δ))
    apply hmain.trans_eq
    dsimp [F]
    rw [Real.div_rpow hkR.le hnR.le, show -1 - (θ - δ) = δ - (1 + θ) by ring,
      Real.rpow_sub hkR, Real.rpow_neg hnR.le]
    field_simp
  have hT : ∑' j : ℕ, ν.real {((j + n + 1 : ℕ) : ℤ)} ≤
      F * ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ - δ)) := by
    rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hpoint (hpsum.mul_left F)
  have hT' : ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} ≤
      F * ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ - δ)) := by
    rw [measureReal_tail_eq_tsum ν n hfin]
    exact hT
  have hθ : 0 < θ := by linarith [hone]
  have hM : 0 < L n / (θ * (n : ℝ) ^ θ) :=
    div_pos (hpos n hnR) (mul_pos hθ (Real.rpow_pos_of_pos hnR _))
  apply (div_le_iff₀ hM).mpr
  calc
    ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} ≤
        F * ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ - δ)) := hT'
    _ ≤ F * ((n : ℝ) ^ (-(θ - δ)) / (θ - δ)) :=
      mul_le_mul_of_nonneg_left (rpow_tail_upper (by linarith) hn1) hF
    _ = θ * (1 + ε) * Real.exp δ / (θ - δ) * (L n / (θ * (n : ℝ) ^ θ)) := by
      dsimp [F]
      have hp : (n : ℝ) ^ (-δ) * (n : ℝ) ^ (-(θ - δ)) = (n : ℝ) ^ (-θ) := by
        rw [← Real.rpow_add hnR]
        congr 1
        ring
      field_simp
      rw [show L n * (n : ℝ) ^ (-δ) * (n : ℝ) ^ (-(θ - δ)) * (n : ℝ) ^ θ =
        L n * ((n : ℝ) ^ (-δ) * (n : ℝ) ^ (-(θ - δ))) * (n : ℝ) ^ θ by ring,
        hp, mul_assoc, ← Real.rpow_add hnR]
      simp

private theorem tail_ratio_lower {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hone : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, θ * (1 - ε) * Real.exp (-δ) / (θ + δ) *
        ((n : ℝ) / ((n : ℝ) + 1)) ^ (θ + δ) ≤
      ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} / (L n / (θ * (n : ℝ) ^ θ)) := by
  obtain ⟨Np, hp⟩ := slow_exp_potter hmeas hpos hslow hδ
  have hloc := hlocal.eventually (Ioi_mem_nhds (show 1 - ε < 1 by linarith))
  obtain ⟨Nl, hl⟩ := eventually_atTop.1 hloc
  have hatom_pos : ∀ᶠ k : ℕ in atTop, 0 < ν.real {(k : ℤ)} := by
    filter_upwards [hlocal.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with k hk hk0
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hd : 0 < L k / (k : ℝ) ^ (1 + θ) :=
      div_pos (hpos k hkR) (Real.rpow_pos_of_pos hkR _)
    exact (div_pos_iff_of_pos_right hd).mp hk
  obtain ⟨Nz, hz⟩ := eventually_atTop.1 hatom_pos
  filter_upwards [eventually_ge_atTop (max (max Np Nl) (max Nz 1))] with n hn
  have hnp : Np ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnl : Nl ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnz : Nz ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn1
  have hfin : ∀ j : ℕ, ν {((j + n + 1 : ℕ) : ℤ)} ≠ ∞ := by
    intro j htop
    have hp := hz (j + n + 1) (le_trans hnz (by omega))
    rw [measureReal_def, htop] at hp
    simp at hp
  have hsum : Summable (fun j : ℕ => ν.real {((j + n + 1 : ℕ) : ℤ)}) :=
    (summable_atoms hone hpos hmeas hslow hlocal).comp_injective (add_left_injective (n + 1))
  have hpsum : Summable (fun j : ℕ => ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ + δ))) :=
    (Real.summable_nat_rpow.mpr (by have hθ := hone; linarith)).comp_injective
      (add_left_injective (n + 1))
  let F : ℝ := (1 - ε) * Real.exp (-δ) * L n * (n : ℝ) ^ δ
  have hF : 0 ≤ F := by
    dsimp [F]
    have h0 : 0 ≤ 1 - ε := by linarith
    have hL := (hpos n hnR).le
    positivity
  have hpoint : ∀ j : ℕ, F * ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ + δ)) ≤
      ν.real {((j + n + 1 : ℕ) : ℤ)} := by
    intro j
    let k : ℕ := j + n + 1
    have hk : Nl ≤ k := le_trans hnl (by dsimp [k]; omega)
    have hnk : n ≤ k := by dsimp [k]; omega
    have hk1 : 1 ≤ k := hn1.trans hnk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk1
    have hLn : 0 < L n := hpos n hnR
    have hLk : 0 < L k := hpos k hkR
    have hpq : 0 < (k : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hkR _
    have hmodel : 0 < L k / (k : ℝ) ^ (1 + θ) := div_pos hLk hpq
    have ha := (lt_div_iff₀ hmodel).mp (hl k hk)
    have hx : 1 ≤ (k : ℝ) / n := (le_div_iff₀ hnR).mpr (by
      simpa only [one_mul] using (show (n : ℝ) ≤ k by exact_mod_cast hnk))
    have hpδ := (hp n hnp ((k : ℝ) / n) hx).1
    have hcast : (n : ℝ) * ((k : ℝ) / n) = (k : ℝ) := by field_simp
    rw [hcast] at hpδ
    have hLbound : Real.exp (-δ) * ((k : ℝ) / n) ^ (-δ) * L n ≤ L k := by
      have := (le_div_iff₀ hLn).mp hpδ
      convert this using 1
    have hmain : (1 - ε) *
        (Real.exp (-δ) * ((k : ℝ) / n) ^ (-δ) * L n / (k : ℝ) ^ (1 + θ)) ≤
          ν.real {(k : ℤ)} := by
      apply ha.le.trans'
      have hfac : 0 ≤ (1 - ε) / (k : ℝ) ^ (1 + θ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hLbound hfac
      convert hm using 1 <;> ring
    change F * (k : ℝ) ^ (-1 - (θ + δ)) ≤ ν.real {(k : ℤ)}
    apply hmain.trans'
    dsimp [F]
    rw [Real.div_rpow hkR.le hnR.le,
      show -1 - (θ + δ) = (-δ) + (-(1 + θ)) by ring,
      Real.rpow_add hkR, Real.rpow_neg hkR.le, Real.rpow_neg hnR.le]
    field_simp
    rw [← Real.rpow_add hkR]
    simp
  have hT : F * ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ + δ)) ≤
      ∑' j : ℕ, ν.real {((j + n + 1 : ℕ) : ℤ)} := by
    rw [← tsum_mul_left]
    exact (hpsum.mul_left F).tsum_le_tsum hpoint hsum
  have hT' : F * ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ + δ)) ≤
      ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} := by
    rw [measureReal_tail_eq_tsum ν n hfin]
    exact hT
  have hθ : 0 < θ := by linarith [hone]
  have hM : 0 < L n / (θ * (n : ℝ) ^ θ) :=
    div_pos (hpos n hnR) (mul_pos hθ (Real.rpow_pos_of_pos hnR _))
  apply (le_div_iff₀ hM).mpr
  calc
    θ * (1 - ε) * Real.exp (-δ) / (θ + δ) *
        ((n : ℝ) / ((n : ℝ) + 1)) ^ (θ + δ) * (L n / (θ * (n : ℝ) ^ θ)) =
        F * (((n : ℝ) + 1) ^ (-(θ + δ)) / (θ + δ)) := by
      dsimp [F]
      rw [Real.div_rpow hnR.le (by linarith), Real.rpow_neg (by linarith : 0 ≤ (n : ℝ) + 1)]
      have hp : (n : ℝ) ^ (θ + δ) = (n : ℝ) ^ θ * (n : ℝ) ^ δ := by
        rw [← Real.rpow_add hnR]
      field_simp
      rw [hp]
      ring
    _ ≤ F * ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ (-1 - (θ + δ)) :=
      mul_le_mul_of_nonneg_left (rpow_tail_lower (by positivity) hn1) hF
    _ ≤ ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} := hT'

private theorem tendsto_tail_ratio_nat {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hone : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} /
      (L n / (θ * (n : ℝ) ^ θ))) atTop (𝓝 1) := by
  have hθ : 0 < θ := by linarith [hone]
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hU : Tendsto (fun N : ℕ => θ * (1 + (N : ℝ)⁻¹) * Real.exp (N : ℝ)⁻¹ /
      (θ - (N : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun N : ℕ => θ * (1 + (N : ℝ)⁻¹)) atTop
        (𝓝 (θ * (1 + 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
    have hexp : Tendsto (fun N : ℕ => Real.exp (N : ℝ)⁻¹) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hinv
    have hden : Tendsto (fun N : ℕ => θ - (N : ℝ)⁻¹) atTop (𝓝 (θ - 0)) :=
      tendsto_const_nhds.sub hinv
    convert (hnum.mul hexp).div hden (by simpa using hθ.ne') using 1
    simp only [mul_one, Real.exp_zero, add_zero, sub_zero, div_self hθ.ne']
  have hD : Tendsto (fun N : ℕ => θ * (1 - (N : ℝ)⁻¹) * Real.exp (-(N : ℝ)⁻¹) /
      (θ + (N : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun N : ℕ => θ * (1 - (N : ℝ)⁻¹)) atTop
        (𝓝 (θ * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    have hninv : Tendsto (fun N : ℕ => -(N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [neg_zero] using hinv.neg
    have hexp : Tendsto (fun N : ℕ => Real.exp (-(N : ℝ)⁻¹)) atTop
        (𝓝 (Real.exp (-0))) := by
      simpa only [Function.comp_def, neg_zero] using
        (Real.continuous_exp.tendsto 0).comp hninv
    have hden : Tendsto (fun N : ℕ => θ + (N : ℝ)⁻¹) atTop (𝓝 (θ + 0)) :=
      tendsto_const_nhds.add hinv
    convert (hnum.mul hexp).div hden (by simpa using hθ.ne') using 1
    simp only [mul_one, neg_zero, Real.exp_zero, add_zero, sub_zero, div_self hθ.ne']
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN, hN1⟩ := ((hD.eventually (Ioi_mem_nhds ha)).and
      (eventually_ge_atTop 2)).exists
    have hNR : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hδ : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNR
    have hδ1 : (N : ℝ)⁻¹ < 1 := by
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast (show 1 < N by omega)
    have hq : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ (θ + (N : ℝ)⁻¹))
        atTop (𝓝 1) := by
      simpa only [Real.one_rpow, Function.comp_def] using
        (Real.continuousAt_rpow_const 1 (θ + (N : ℝ)⁻¹)
          (Or.inr (by positivity))).tendsto.comp
            (tendsto_natCast_div_add_atTop (1 : ℝ))
    have hlim := (tendsto_const_nhds (x := θ * (1 - (N : ℝ)⁻¹) *
      Real.exp (-(N : ℝ)⁻¹) / (θ + (N : ℝ)⁻¹))).mul hq
    rw [mul_one] at hlim
    filter_upwards [tail_ratio_lower hone hpos hmeas hslow hlocal hδ hδ1 hδ,
      hlim.eventually (Ioi_mem_nhds hN)] with n hn hq
    exact hq.trans_le hn
  · intro b hb
    obtain ⟨N, hN, hN1⟩ := ((hU.eventually (Iio_mem_nhds hb)).and
      (eventually_ge_atTop 2)).exists
    have hNR : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hδ : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNR
    have hδθ : (N : ℝ)⁻¹ < θ := by
      have : (N : ℝ)⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀
        exact_mod_cast (show 1 ≤ N by omega)
      have hθ1 := hone
      linarith
    filter_upwards [tail_ratio_upper hone hpos hmeas hslow hlocal hδ hδ hδθ] with n hn
    exact hn.trans_lt hN

private theorem measureReal_tail_floor (ν : Measure ℤ) {x : ℝ} (hx : 0 ≤ x) :
    ν.real {z : ℤ | x < (z : ℝ)} = ν.real {z : ℤ | (⌊x⌋₊ : ℝ) < (z : ℝ)} := by
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    exact lt_of_le_of_lt (Nat.floor_le hx) h
  · intro h
    have hz : (⌊x⌋₊ : ℤ) < z := by exact_mod_cast h
    have hzx : ((⌊x⌋₊ : ℤ) + 1 : ℤ) ≤ z := by omega
    have hzx' : (⌊x⌋₊ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzx
    exact lt_of_lt_of_le (Nat.lt_floor_add_one x) hzx'

private theorem tendsto_floor_slow_ratio {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hL : SlowlyVarying L) :
    Tendsto (fun x : ℝ => L ⌊x⌋₊ / L x) atTop (𝓝 1) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨X, hX⟩ := BGW.Analysis.RegularVariation.SlowVariation.slow_uniform_convergence
    hmeas (fun x hx => (hpos x hx).le) hL (show 0 < (1 / 2 : ℝ) by norm_num)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hε
  refine ⟨max X 2, fun x hx => ?_⟩
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hq : (⌊x⌋₊ : ℝ) / x ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hx0]
      have hfl := Nat.lt_floor_add_one x
      have hfn := Nat.floor_le (show 0 ≤ x by linarith)
      linarith
    · exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)
  have h := hX x hxX _ hq
  have hcast : ((⌊x⌋₊ : ℝ) / x) * x = (⌊x⌋₊ : ℝ) := by field_simp
  rw [hcast] at h
  simpa only [Real.dist_eq, sub_zero] using h

private theorem tendsto_tail_ratio_real {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hone : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)} /
      (L x / (θ * x ^ θ))) atTop (𝓝 1) := by
  have hθ : 0 < θ := by linarith [hone]
  have htail := (tendsto_tail_ratio_nat hone hpos hmeas hslow hlocal).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  have hL := tendsto_floor_slow_ratio hmeas hpos hslow
  have hq : Tendsto (fun x : ℝ => x / (⌊x⌋₊ : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using (tendsto_nat_floor_div_atTop (R := ℝ)).inv₀ one_ne_zero
  have hp : Tendsto (fun x : ℝ => (x / (⌊x⌋₊ : ℝ)) ^ θ) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 θ (Or.inr hθ.le)).tendsto.comp hq
  have h := (htail.mul hL).mul hp
  rw [one_mul, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hfl : 0 < (⌊x⌋₊ : ℝ) := by
    have := Nat.floor_pos.mpr hx
    exact_mod_cast this
  have hLx : L x ≠ 0 := (hpos x hx0).ne'
  have hLfl : L ⌊x⌋₊ ≠ 0 := (hpos _ hfl).ne'
  have hpx : x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have hpf : (⌊x⌋₊ : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hfl _).ne'
  rw [measureReal_tail_floor ν hx0.le]
  simp only [Function.comp_def]
  rw [Real.div_rpow hx0.le hfl.le]
  field_simp

/-- Generic atom-to-tail regular variation bridge used by the local big-jump estimates. -/
theorem tail_isRegVaryAtTop_aux {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hone : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)) :
    IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ) := by
  intro c hc
  have hU := tendsto_tail_ratio_real hone hpos hmeas hslow hlocal
  have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hUc : Tendsto (fun x : ℝ => ν.real {z : ℤ | c * x < (z : ℝ)} /
      (L (c * x) / (θ * (c * x) ^ θ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using hU.comp hcx
  have hdiv := hUc.div hU one_ne_zero
  have hL := hslow c hc
  have hp : Tendsto (fun x : ℝ => x ^ θ / (c * x) ^ θ) atTop (𝓝 (c ^ (-θ))) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.mul_rpow hc.le hx.le, Real.rpow_neg hc.le]
    field_simp
  have h := (hdiv.mul hL).mul hp
  simp only [one_div, inv_one, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hU.eventually (eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0))] with x hx hUx
  have hxpow : x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hcxpow : (c * x) ^ θ ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hc hx) _).ne'
  have hLx : L x ≠ 0 := (hpos x hx).ne'
  have hLcx : L (c * x) ≠ 0 := (hpos _ (mul_pos hc hx)).ne'
  have hθ : θ ≠ 0 := by linarith [hone]
  have hTx : ν.real {z : ℤ | x < (z : ℝ)} ≠ 0 := by
    intro hzero
    apply hUx
    rw [hzero]
    simp
  simp only [Pi.div_apply]
  field_simp

end

end BGW.Probability.OneLargeJump
