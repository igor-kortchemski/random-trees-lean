/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.ArmendarizLoulakis
public import BGW.Analysis.RegularVariation.Defs

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.MeasureTheory.Measure.Continuity
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.Probability.OneLargeJump.LocalBigJumpAux
import all BGW.Probability.OneLargeJump.LocalBigJumpAuxModerateRatio
import all BGW.Probability.OneLargeJump.LocalBigJumpAuxWindows
import all BGW.Probability.OneLargeJump.LocalBigJumpLinearAux
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local big-jump estimates for regularly varying integer steps

An integer step law `ν` with no step below `-1` whose atoms satisfy
`ν{k} ∼ L(k) / k ^ (1 + θ)`, `θ > 1`, `L` slowly varying, is *locally regularly varying*.
This module develops its local estimates and their consequences for the first-maximum
swap-and-drop residual.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal Asymptotics
open Asymptotics
open BGW.Analysis.RegularVariation
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)

noncomputable section

/-- An integer step law is *locally regularly varying* of index `1 + θ`, `θ > 1`, with slowly
varying function `L`: it has no step below `-1` and its atoms satisfy
`ν{k} ∼ L(k) / k ^ (1 + θ)` as `k → ∞` along the naturals. The model `L` is positive on
`(0, ∞)`, measurable and slowly varying. That `ν` is a probability measure is not a field;
theorems take `[IsProbabilityMeasure ν]` separately. Integrability, the regularly varying tail
and uniqueness of `θ` are theorems (`integrable`, `tail_isRegVaryAtTop`, `index_eq`). -/
structure IsLocalRegVaryStepLaw (ν : Measure ℤ) (θ : ℝ) (L : ℝ → ℝ) : Prop where
  /-- The index exceeds one. For a probability law, the full bundle implies a finite mean;
  the bundle alone permits infinite mass at `-1`. -/
  one_lt : 1 < θ
  /-- No step below `-1` (downward skip-free walk). -/
  skipFree : ν {z : ℤ | z < -1} = 0
  /-- The slowly varying model is positive on `(0, ∞)`. -/
  pos : ∀ x : ℝ, 0 < x → 0 < L x
  /-- The slowly varying model is measurable. -/
  measurable : Measurable L
  /-- The model is slowly varying at infinity. -/
  slowlyVarying : SlowlyVarying L
  /-- Local asymptotic of the atoms: `ν{k} / (L k / k ^ (1 + θ)) → 1`. -/
  local_asymp : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
    (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)

namespace IsLocalRegVaryStepLaw

variable {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}

private theorem localAtom_isEquivalent (hν : IsLocalRegVaryStepLaw ν θ L) :
    (fun k : ℕ => ν.real {(k : ℤ)}) ~[atTop]
      (fun k : ℕ => L k / (k : ℝ) ^ (1 + θ)) :=
  isEquivalent_of_tendsto_one hν.local_asymp

private theorem tendsto_atom_two_mul_ratio (hν : IsLocalRegVaryStepLaw ν θ L) :
    Tendsto (fun k : ℕ => ν.real {((2 * k : ℕ) : ℤ)} / ν.real {(k : ℤ)})
      atTop (𝓝 ((2 : ℝ) ^ (1 + θ))⁻¹) := by
  have htwo : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have hscaled := (localAtom_isEquivalent hν).comp_tendsto htwo
  have hequiv := hscaled.div (localAtom_isEquivalent hν)
  have hL : Tendsto (fun k : ℕ => L (2 * (k : ℝ)) / L k) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using
      (hν.slowlyVarying 2 (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hmodel : Tendsto
      (fun k : ℕ => (L ↑(2 * k) / ((2 * k : ℕ) : ℝ) ^ (1 + θ)) /
        (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 ((2 : ℝ) ^ (1 + θ))⁻¹) := by
    have hlim := hL.div_const ((2 : ℝ) ^ (1 + θ))
    apply Tendsto.congr' _ (by simpa only [one_div] using hlim)
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num) hkR.le]
    have hL2 : L (2 * (k : ℝ)) ≠ 0 := (hν.pos _ (by positivity)).ne'
    have hLk : L k ≠ 0 := (hν.pos _ hkR).ne'
    have hpow2 : (2 : ℝ) ^ (1 + θ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hpowk : (k : ℝ) ^ (1 + θ) ≠ 0 := (Real.rpow_pos_of_pos hkR _).ne'
    field_simp
  apply hequiv.symm.tendsto_nhds
  apply Tendsto.congr' _ hmodel
  filter_upwards [] with k
  simp only [Function.comp_apply, Pi.div_apply, Nat.cast_mul, Nat.cast_ofNat]

private theorem translatedStepLaw_real_Ioc_aux (ν : Measure ℤ) (γ x : ℝ) :
    (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {(⌊x - γ⌋ + 1 : ℤ)} := by
  have hf : Measurable (fun z : ℤ => (z : ℝ) + γ) := by fun_prop
  have hpre : (fun z : ℤ => (z : ℝ) + γ) ⁻¹' Set.Ioc x (x + 1) =
      {(⌊x - γ⌋ + 1 : ℤ)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxz, hzx⟩
      have hfloor : ⌊x - γ⌋ = z - 1 := Int.floor_eq_iff.mpr (by
        constructor <;> push_cast <;> linarith)
      omega
    · rintro rfl
      have hlo := Int.floor_le (x - γ)
      have hhi := Int.lt_floor_add_one (x - γ)
      push_cast
      constructor <;> linarith
  change ((ν.map (fun z : ℤ => (z : ℝ) + γ)) (Set.Ioc x (x + 1))).toReal = _
  rw [Measure.map_apply hf measurableSet_Ioc, hpre, measureReal_def]

private theorem translatedStepLaw_real_Ioi_aux (ν : Measure ℤ) (γ x : ℝ) :
    (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioi x) =
      ν.real {z : ℤ | x - γ < (z : ℝ)} := by
  have hf : Measurable (fun z : ℤ => (z : ℝ) + γ) := by fun_prop
  have hpre : (fun z : ℤ => (z : ℝ) + γ) ⁻¹' Set.Ioi x =
      {z : ℤ | x - γ < (z : ℝ)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  change ((ν.map (fun z : ℤ => (z : ℝ) + γ)) (Set.Ioi x)).toReal = _
  rw [Measure.map_apply hf measurableSet_Ioi, hpre, measureReal_def]

/-- A locally regularly varying probability step law has a finite first moment, since `θ > 1`.
-/
theorem integrable [IsProbabilityMeasure ν] (hν : IsLocalRegVaryStepLaw ν θ L) :
    Integrable (fun z : ℤ => (z : ℝ)) ν := by
  let η := (1 + θ) / 2
  have hη : 1 < η := by dsimp [η]; linarith [hν.one_lt]
  have hηθ : η < θ := by dsimp [η]; linarith [hν.one_lt]
  have hslow := (BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
    hν.measurable (fun x hx => (hν.pos x hx).le) hν.slowlyVarying
    (show 0 < θ - η by linarith)).comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun k : ℕ => (k : ℝ) * ν.real {(k : ℤ)} * (k : ℝ) ^ η)
      atTop (𝓝 0) := by
    have h := hν.local_asymp.mul hslow
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hL : 0 < L k := hν.pos k hkR
    have hp : 0 < (k : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hkR _
    have hpe : (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ η =
        (k : ℝ) ^ (1 + θ) * (k : ℝ) ^ (η - θ) := by
      calc
        (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ η = (k : ℝ) ^ (1 + η) :=
          (Real.rpow_add hkR (1 : ℝ) η).symm
        _ = (k : ℝ) ^ (1 + θ + (η - θ)) := by congr 1; ring
        _ = (k : ℝ) ^ (1 + θ) * (k : ℝ) ^ (η - θ) := Real.rpow_add hkR _ _
    simp only [Function.comp_apply]
    symm
    calc
      (k : ℝ) * ν.real {(k : ℤ)} * (k : ℝ) ^ η =
          ν.real {(k : ℤ)} * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ η) := by
        simp only [Real.rpow_one]
        ring
      _ = ν.real {(k : ℤ)} * ((k : ℝ) ^ (1 + θ) * (k : ℝ) ^ (η - θ)) := by
        rw [hpe]
      _ = ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ (1 + θ)) *
          ((k : ℝ) ^ (-(θ - η)) * L k) := by
        rw [neg_sub]
        field_simp
  have hbound : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) * ν.real {(k : ℤ)} ≤ (k : ℝ) ^ (-η) := by
    have he := hprod.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [he, eventually_gt_atTop 0] with k hk hk0
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hp : 0 < (k : ℝ) ^ η := Real.rpow_pos_of_pos hkR _
    have hk' : (k : ℝ) * ν.real {(k : ℤ)} < 1 / (k : ℝ) ^ η :=
      (lt_div_iff₀ hp).mpr hk
    calc
      (k : ℝ) * ν.real {(k : ℤ)} ≤ 1 / (k : ℝ) ^ η := hk'.le
      _ = (k : ℝ) ^ (-η) := by rw [Real.rpow_neg hkR.le, one_div]
  have hnat : Summable (fun k : ℕ => ν.real {(k : ℤ)} * |(k : ℝ)|) := by
    apply (Real.summable_nat_rpow.mpr (show -η < -1 by linarith)).of_norm_bounded_eventually_nat
    filter_upwards [hbound] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg (abs_nonneg _))]
    simpa only [abs_of_nonneg (show 0 ≤ (k : ℝ) by positivity), mul_comm] using hk
  have hneg : Summable (fun k : ℕ => ν.real {(-(k : ℤ))} * |((-(k : ℤ) : ℤ) : ℝ)|) := by
    apply (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hlt : (-(k : ℤ) : ℤ) < -1 := by omega
    have hz : ν.real {(-(k : ℤ) : ℤ)} = 0 := by
      apply le_antisymm _ measureReal_nonneg
      calc
        ν.real {(-(k : ℤ) : ℤ)} ≤ ν.real {z : ℤ | z < -1} :=
          measureReal_mono (by simp [hlt])
        _ = 0 := by simp [measureReal_def, hν.skipFree]
    simp [hz]
  have hint : Summable (fun z : ℤ => ν.real {z} * |(z : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat, hneg⟩
  have hi : IntegrableOn (fun z : ℤ => (z : ℝ)) (⋃ z : ℤ, {z}) ν := by
    apply integrableOn_iUnion_of_summable_integral_norm (s := fun z : ℤ => {z})
    · intro z
      simp
    · convert hint using 1
      ext z
      simp only [integral_singleton, measureReal_def, Real.norm_eq_abs, smul_eq_mul]
  have hu : (⋃ z : ℤ, {z}) = Set.univ := by ext; simp
  rw [hu, integrableOn_univ] at hi
  exact hi

/-- The index is determined by the law: two local regular-variation bundles for the same `ν`
have the same `θ`. Used to exclude laws from the moderate regime. No probability instance is
required: the comparison concerns large atoms, and early `⊤` measure values become real zero. -/
theorem index_eq {θ' : ℝ} {L' : ℝ → ℝ} (hν : IsLocalRegVaryStepLaw ν θ L)
    (hν' : IsLocalRegVaryStepLaw ν θ' L') : θ = θ' := by
  have h := tendsto_nhds_unique (tendsto_atom_two_mul_ratio hν)
    (tendsto_atom_two_mul_ratio hν')
  have hp : (2 : ℝ) ^ (1 + θ) = 2 ^ (1 + θ') := inv_injective h
  have he := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1)).mp hp
  linarith

/-- The strict right tail `x ↦ ν{z > x}` is regularly varying of index `-θ` (summation of the
local asymptotic). This is the hypothesis of `isStableAttracted_of_regVary_tail`. No probability
instance is required: the conclusion concerns large atoms and tails, and early `⊤` measure values
become real zero. -/
theorem tail_isRegVaryAtTop (hν : IsLocalRegVaryStepLaw ν θ L) :
    IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ) := by
  exact tail_isRegVaryAtTop_aux hν.one_lt hν.pos hν.measurable hν.slowlyVarying hν.local_asymp

/-- For every translation `γ` and every threshold `d → ∞`, the one-step window mass of
`(x, x + 1]` is eventually positive, uniformly for `x ≥ d n`: the window carries the single
atom `⌊x - γ⌋ + 1`, whose mass is positive for large indices by `translatedStepLaw_real_Ioc`.
No probability instance is required: only large atoms matter, and early `⊤` measure values become
real zero. -/
theorem window_pos (hν : IsLocalRegVaryStepLaw ν θ L) (γ : ℝ) {d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      0 < (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) := by
  have hlocal : ∀ᶠ k : ℕ in atTop, 0 < ν.real {(k : ℤ)} := by
    filter_upwards [hν.local_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with k hk hk0
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hden : 0 < L k / (k : ℝ) ^ (1 + θ) :=
      div_pos (hν.pos k hkR) (Real.rpow_pos_of_pos hkR _)
    have hratio : 0 < ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ (1 + θ)) := hk
    exact (div_pos_iff_of_pos_right hden).mp hratio
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlocal
  filter_upwards [hd.eventually (eventually_ge_atTop ((N : ℝ) + |γ| + 1))] with n hn
  intro x hx
  rw [translatedStepLaw_real_Ioc_aux]
  let z : ℤ := ⌊x - γ⌋ + 1
  have hzreal : (N : ℝ) ≤ (z : ℝ) := by
    have hfloor := Int.sub_one_lt_floor (x - γ)
    have hγ : γ ≤ |γ| := le_abs_self γ
    dsimp [z]
    push_cast
    linarith
  have hzInt : (N : ℤ) ≤ z := by exact_mod_cast hzreal
  have hz0 : 0 ≤ z := (Nat.cast_nonneg N).trans hzInt
  let k := z.toNat
  have hkz : (k : ℤ) = z := Int.toNat_of_nonneg hz0
  have hNk : N ≤ k := by
    rw [← Int.ofNat_le, hkz]
    exact hzInt
  change 0 < ν.real {z}
  rw [← hkz]
  exact hN k hNk

private theorem uniform_atom_ratio {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hν : IsLocalRegVaryStepLaw ν θ L) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ z w : ℕ, N ≤ w →
      |(z : ℝ) / w - 1| ≤ δ → |ν.real {(z : ℤ)} / ν.real {(w : ℤ)} - 1| ≤ τ := by
  let η := min (τ / 20) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hητ : 20 * η ≤ τ := by
    have := min_le_left (τ / 20) (1 / 4)
    dsimp [η]
    linarith
  have hAev : ∀ᶠ k : ℕ in atTop,
      |ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ (1 + θ)) - 1| < η := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hν.local_asymp η hη
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa only [Real.dist_eq] using hN k hk
  obtain ⟨Na, hNa⟩ := eventually_atTop.1 hAev
  obtain ⟨X, hX⟩ := BGW.Analysis.RegularVariation.SlowVariation.slow_uniform_convergence
    hν.measurable (fun x hx => (hν.pos x hx).le) hν.slowlyVarying
    (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 2) hη
  obtain ⟨Nx, hNx⟩ := exists_nat_ge X
  let q := 1 + θ
  have hq : 0 < q := by dsimp [q]; linarith [hν.one_lt]
  obtain ⟨δ₀, hδ₀, hpow⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 1 (-q) (Or.inl one_ne_zero)) η hη
  refine ⟨max (2 * Na) Nx, min (δ₀ / 2) (1 / 2), by positivity,
    min_le_right _ _, fun z w hN hr => ?_⟩
  have hδ : 0 < min (δ₀ / 2) (1 / 2) := by positivity
  have hδδ₀ : min (δ₀ / 2) (1 / 2) ≤ δ₀ :=
    (min_le_left _ _).trans (by linarith)
  have hδhalf : min (δ₀ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hwNa : Na ≤ w := (Nat.le_mul_of_pos_left Na (by norm_num)).trans
    ((le_max_left _ _).trans hN)
  have hwNx : Nx ≤ w := (le_max_right _ _).trans hN
  have hwR : 0 < (w : ℝ) := by
    have hNw : 0 < w := by
      by_contra h
      have : w = 0 := Nat.eq_zero_of_not_pos h
      subst w
      simp at hr
      linarith
    exact_mod_cast hNw
  have hr0 : 0 < (z : ℝ) / w := by
    have hlow := (abs_le.1 hr).1
    linarith
  have hzR : 0 < (z : ℝ) := (div_pos_iff_of_pos_right hwR).1 hr0
  have hz : 0 < z := by exact_mod_cast hzR
  have hw : 0 < w := by exact_mod_cast hwR
  have hrIcc : (z : ℝ) / w ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have hlo := (abs_le.1 hr).1
    have hhi := (abs_le.1 hr).2
    constructor <;> linarith
  have hzNa : Na ≤ z := by
    have hw2 : 2 * Na ≤ w := (le_max_left _ _).trans hN
    have hw2R : (2 * Na : ℕ) ≤ w := hw2
    have hw2R' : (2 * Na : ℝ) ≤ w := by exact_mod_cast hw2R
    have hzlo := (le_div_iff₀ hwR).mp hrIcc.1
    have hzNaR : (Na : ℝ) ≤ z := by nlinarith
    exact_mod_cast hzNaR
  have hzerr := hNa z hzNa
  have hwerr := hNa w hwNa
  have hXw : X ≤ (w : ℝ) := hNx.trans (by exact_mod_cast hwNx)
  have hLerr := hX w hXw ((z : ℝ) / w) hrIcc
  have hLcast : ((z : ℝ) / w) * w = (z : ℝ) := by field_simp
  rw [hLcast] at hLerr
  have hPerr : |(z / (w : ℝ)) ^ (-q) - 1| < η := by
    simpa only [Real.dist_eq, Real.one_rpow] using
      hpow (by
        simpa only [Real.dist_eq, Real.one_rpow] using
          lt_of_le_of_lt hr (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  have hzmodel : 0 < L z / (z : ℝ) ^ q := by
    apply div_pos (hν.pos z hzR)
    dsimp [q]
    exact Real.rpow_pos_of_pos hzR _
  have hwmodel : 0 < L w / (w : ℝ) ^ q := by
    apply div_pos (hν.pos w hwR)
    dsimp [q]
    exact Real.rpow_pos_of_pos hwR _
  have hzA : 0 < ν.real {(z : ℤ)} / (L z / (z : ℝ) ^ q) := by
    have := (abs_lt.1 hzerr).1
    linarith
  have hwA : 0 < ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q) := by
    have := (abs_lt.1 hwerr).1
    linarith
  let a := (ν.real {(z : ℤ)} / (L z / (z : ℝ) ^ q)) /
    (ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q))
  let b := L z / L w
  let d := ((z : ℝ) / w) ^ (-q)
  have ha : |a - 1| ≤ 4 * η := by
    have habw : 1 / 2 < ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q) := by
      have hlo := (abs_lt.1 hwerr).1
      have hη4 : η ≤ 1 / 4 := min_le_right _ _
      linarith
    have htri : |(ν.real {(z : ℤ)} / (L z / (z : ℝ) ^ q)) -
        (ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q))| ≤ 2 * η := by
      calc
        _ = |(ν.real {(z : ℤ)} / (L z / (z : ℝ) ^ q) - 1) -
            (ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q) - 1)| := by congr 1; ring
        _ ≤ |ν.real {(z : ℤ)} / (L z / (z : ℝ) ^ q) - 1| +
            |ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q) - 1| := abs_sub _ _
        _ ≤ 2 * η := by linarith
    have hwa : ν.real {(w : ℤ)} ≠ 0 := by
      have hp := (div_pos_iff_of_pos_right hwmodel).mp hwA
      exact hp.ne'
    have heq : a - 1 = ((ν.real {(z : ℤ)} / (L z / (z : ℝ) ^ q)) -
        (ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q))) /
          (ν.real {(w : ℤ)} / (L w / (w : ℝ) ^ q)) := by
      dsimp [a]
      field_simp [hwA.ne', hwa, (hν.pos z hzR).ne', (hν.pos w hwR).ne']
    rw [heq, abs_div, abs_of_pos hwA, div_le_iff₀ hwA]
    nlinarith
  have hb : |b - 1| < η := hLerr
  have hd : |d - 1| < η := hPerr
  have ha0 : 0 < a := div_pos hzA hwA
  have hb0 : 0 < b := div_pos (hν.pos z hzR) (hν.pos w hwR)
  have hd0 : 0 < d := Real.rpow_pos_of_pos hr0 _
  have hb2 : b < 2 := by have := (abs_lt.1 hb).2; linarith
  have hd2 : d < 2 := by have := (abs_lt.1 hd).2; linarith
  have heq : ν.real {(z : ℤ)} / ν.real {(w : ℤ)} = a * b * d := by
    have hza : ν.real {(z : ℤ)} ≠ 0 := by
      have := (div_pos_iff_of_pos_right hzmodel).mp hzA
      exact this.ne'
    have hwa : ν.real {(w : ℤ)} ≠ 0 := by
      have := (div_pos_iff_of_pos_right hwmodel).mp hwA
      exact this.ne'
    have hzmodene := hzmodel.ne'
    have hwmodene := hwmodel.ne'
    have hLz := (hν.pos z hzR).ne'
    have hLw := (hν.pos w hwR).ne'
    dsimp [a, b, d, q] at *
    rw [Real.div_rpow hzR.le hwR.le, Real.rpow_neg hzR.le, Real.rpow_neg hwR.le]
    field_simp
  rw [heq]
  calc
    |a * b * d - 1| = |(a - 1) * b * d + (b - 1) * d + (d - 1)| := by congr 1; ring
    _ ≤ |(a - 1) * b * d| + |(b - 1) * d| + |d - 1| := (abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a - 1| * b * d + |b - 1| * d + |d - 1| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb0, abs_of_pos hd0]
    _ ≤ 20 * η := by
      have h1 : |a - 1| * b * d ≤ 16 * η := by
        calc
          |a - 1| * b * d ≤ (4 * η) * 2 * 2 := by gcongr
          _ = 16 * η := by ring
      have h2 : |b - 1| * d ≤ 2 * η := by
        calc
          |b - 1| * d ≤ η * 2 := by gcongr
          _ = 2 * η := by ring
      linarith
    _ ≤ τ := hητ

/-- **Window ratio (AL (3.2)).** If `ℓ → ∞` and `c n = o(ℓ n)`, then for all `A, τ > 0`,
eventually `|ν̄(x - y, x - y + 1] / ν̄(x, x + 1] - 1| ≤ τ` uniformly for `x ≥ ℓ n` and
`|y| ≤ A c n`, where `ν̄ = ν.map (z ↦ z + γ)`. The one-sided AL hypothesis `h32`
follows from
`neg_abs_le`. Any translation `γ` is allowed. No probability instance is required: the conclusion
concerns large atoms, and early `⊤` measure values become real zero. If `c n < 0`, the shift
premise is empty; if `c n = 0`, only the zero shift occurs. Applications to `al_criterion`
separately supply eventual `0 < c n`. -/
theorem window_ratio (hν : IsLocalRegVaryStepLaw ν θ L) (γ : ℝ) {ℓ c : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop atTop) (hcℓ : Tendsto (fun n : ℕ => c n / ℓ n) atTop (𝓝 0)) :
    ∀ A > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ,
      ℓ n ≤ x → |y| ≤ A * c n →
      |(ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc (x - y) (x - y + 1)) /
          (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) - 1| ≤ τ := by
  intro A hA τ hτ
  obtain ⟨N, δ, hδ, hδhalf, hunif⟩ := uniform_atom_ratio hν hτ
  have hc : ∀ᶠ n : ℕ in atTop, c n / ℓ n < δ / (4 * A) :=
    hcℓ.eventually (Iio_mem_nhds (by positivity))
  have hlarge : ∀ᶠ n : ℕ in atTop,
      2 * ((N : ℝ) + |γ| + 2) ≤ ℓ n :=
    hℓ.eventually (eventually_ge_atTop _)
  have hone : ∀ᶠ n : ℕ in atTop, 1 ≤ (δ / 4) * ℓ n := by
    filter_upwards [hℓ.eventually (eventually_ge_atTop (4 / δ))] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn (show 0 ≤ δ / 4 by positivity)
    calc
      1 = (δ / 4) * (4 / δ) := by field_simp
      _ ≤ (δ / 4) * ℓ n := hmul
  filter_upwards [hc, hlarge, hone] with n hcn hn h1n
  intro x y hx hy
  have hℓ0 : 0 < ℓ n := by
    have hN : 0 ≤ (N : ℝ) + |γ| + 2 := by positivity
    nlinarith
  have hℓγ : 2 * |γ| ≤ ℓ n := by
    have h0 : 0 ≤ (N : ℝ) := by positivity
    linarith
  have hAc : A * c n ≤ (δ / 4) * ℓ n := by
    have heq : A * c n = (A * ℓ n) * (c n / ℓ n) := by field_simp
    rw [heq]
    calc
      (A * ℓ n) * (c n / ℓ n) ≤ (A * ℓ n) * (δ / (4 * A)) := by
        gcongr
      _ = (δ / 4) * ℓ n := by field_simp
  let wi : ℤ := ⌊x - γ⌋ + 1
  let zi : ℤ := ⌊x - y - γ⌋ + 1
  have hwi : ℓ n / 2 < (wi : ℝ) := by
    have hf := Int.lt_floor_add_one (x - γ)
    have hγ : γ ≤ |γ| := le_abs_self γ
    dsimp [wi]
    push_cast
    linarith
  have hzw : |(zi : ℝ) - (wi : ℝ)| ≤ |y| + 1 := by
    have hz1 := Int.sub_one_lt_floor (x - y - γ)
    have hz2 := Int.floor_le (x - y - γ)
    have hw1 := Int.sub_one_lt_floor (x - γ)
    have hw2 := Int.floor_le (x - γ)
    have hylo := neg_abs_le y
    have hyhi := le_abs_self y
    apply abs_le.2
    dsimp [zi, wi]
    push_cast
    constructor <;> linarith
  have hy0 : 0 ≤ A * c n := (abs_nonneg y).trans hy
  have hsmall : |y| + 1 ≤ (δ / 2) * ℓ n := by
    calc
      |y| + 1 ≤ A * c n + 1 := by linarith
      _ ≤ (δ / 4) * ℓ n + (δ / 4) * ℓ n := add_le_add hAc h1n
      _ = (δ / 2) * ℓ n := by ring
  have hzi : 0 < (zi : ℝ) := by
    have hlow := (abs_le.1 hzw).1
    have hδℓ : (δ / 2) * ℓ n ≤ ℓ n / 4 := by
      have hδ' : δ ≤ 1 / 2 := hδhalf
      nlinarith
    have hbound : |y| + 1 ≤ ℓ n / 4 := hsmall.trans hδℓ
    linarith
  have hwi0 : 0 ≤ wi := by
    have : 0 < (wi : ℝ) := by linarith
    exact_mod_cast this.le
  have hzi0 : 0 ≤ zi := by exact_mod_cast hzi.le
  let w := wi.toNat
  let z := zi.toNat
  have hwcast : (w : ℤ) = wi := Int.toNat_of_nonneg hwi0
  have hzcast : (z : ℤ) = zi := Int.toNat_of_nonneg hzi0
  have hwR : 0 < (w : ℝ) := by
    rw [← Int.cast_natCast, hwcast]
    linarith
  have hNw : N ≤ w := by
    have hreal : (N : ℝ) ≤ (wi : ℝ) := by
      have hN0 : 0 ≤ |γ| + 2 := by positivity
      linarith
    have hi : (N : ℤ) ≤ wi := by exact_mod_cast hreal
    rw [← hwcast] at hi
    exact_mod_cast hi
  have hratio : |(z : ℝ) / w - 1| ≤ δ := by
    have hze : (z : ℝ) = (zi : ℝ) := by exact_mod_cast hzcast
    have hwe : (w : ℝ) = (wi : ℝ) := by exact_mod_cast hwcast
    rw [hze, hwe, show (zi : ℝ) / (wi : ℝ) - 1 =
      ((zi : ℝ) - (wi : ℝ)) / (wi : ℝ) by
        field_simp [ne_of_gt (show 0 < (wi : ℝ) by linarith)]]
    rw [abs_div, abs_of_pos (show 0 < (wi : ℝ) by linarith),
      div_le_iff₀ (show 0 < (wi : ℝ) by linarith)]
    calc
      |(zi : ℝ) - (wi : ℝ)| ≤ |y| + 1 := hzw
      _ ≤ (δ / 2) * ℓ n := hsmall
      _ ≤ δ * (wi : ℝ) := by nlinarith
  have hresult := hunif z w hNw hratio
  rw [translatedStepLaw_real_Ioc_aux, translatedStepLaw_real_Ioc_aux]
  change |ν.real {zi} / ν.real {wi} - 1| ≤ τ
  rw [← hzcast, ← hwcast]
  exact hresult

/-- **Shifted maximum tail (AL `hmax`).** If `ℓ → ∞`, `c n = o(ℓ n)` and
`n ν̄(ℓ n, ∞) → 0`, then `n ν̄(ℓ n - A c n, ∞) → 0` for every `A > 0`,
by regular variation of
the tail. At `ℓ n = ε n` the premise holds by integrability; in the moderate regime it follows
from the scale inputs. No probability instance is required: the conclusion concerns large tails,
and early `⊤` measure values become real zero. -/
theorem tail_shift (hν : IsLocalRegVaryStepLaw ν θ L) (γ : ℝ) {ℓ c : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop atTop) (hcℓ : Tendsto (fun n : ℕ => c n / ℓ n) atTop (𝓝 0))
    (hℓ0 : Tendsto (fun n : ℕ => (n : ℝ) *
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioi (ℓ n))) atTop (𝓝 0)) :
    ∀ A > 0, Tendsto (fun n : ℕ => (n : ℝ) *
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        (Set.Ioi (ℓ n - A * c n))) atTop (𝓝 0) := by
  intro A hA
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  let t : ℕ → ℝ := fun n => ℓ n - γ
  let r : ℝ := (1 / 2 : ℝ) ^ (-θ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have htTop : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hℓ.eventually (eventually_ge_atTop (b + γ))] with n hn
    dsimp [t]
    linarith
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) * T (t n)) atTop (𝓝 0) := by
    apply hℓ0.congr'
    filter_upwards [] with n
    rw [translatedStepLaw_real_Ioi_aux]
  have hrv : Tendsto (fun n : ℕ => T ((1 / 2 : ℝ) * t n) / T (t n))
      atTop (𝓝 r) := by
    have h := (hν.tail_isRegVaryAtTop (1 / 2 : ℝ) (by norm_num)).comp htTop
    exact h
  have hratio : ∀ᶠ n : ℕ in atTop, 0 < T ((1 / 2 : ℝ) * t n) / T (t n) ∧
      T ((1 / 2 : ℝ) * t n) / T (t n) < r + 1 := by
    filter_upwards [hrv.eventually (Ioi_mem_nhds hr),
      hrv.eventually (Iio_mem_nhds (show r < r + 1 by linarith))] with n hlo hhi
    exact ⟨hlo, hhi⟩
  have hc : ∀ᶠ n : ℕ in atTop, c n / ℓ n < 1 / (4 * A) :=
    hcℓ.eventually (Iio_mem_nhds (by positivity))
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 * |γ| + 1 ≤ ℓ n :=
    hℓ.eventually (eventually_ge_atTop _)
  have hupper : Tendsto (fun n : ℕ => (r + 1) * ((n : ℝ) * T (t n)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hbase
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [] with n
    positivity
  · filter_upwards [hratio, hc, hlarge] with n hrn hcn hn
    have hℓpos : 0 < ℓ n := by
      have := abs_nonneg γ
      linarith
    have hAc : A * c n ≤ ℓ n / 4 := by
      have heq : A * c n = (A * ℓ n) * (c n / ℓ n) := by field_simp
      rw [heq]
      calc
        (A * ℓ n) * (c n / ℓ n) ≤ (A * ℓ n) * (1 / (4 * A)) := by gcongr
        _ = ℓ n / 4 := by field_simp
    have hscale : (1 / 2 : ℝ) * t n ≤ ℓ n - A * c n - γ := by
      have hγ : γ ≤ |γ| := le_abs_self γ
      dsimp [t]
      nlinarith
    have hden : 0 < T (t n) := by
      by_contra hnot
      have hz : T (t n) = 0 := le_antisymm (le_of_not_gt hnot) measureReal_nonneg
      rw [hz, div_zero] at hrn
      exact (lt_irrefl 0 hrn.1)
    have hnum : 0 < T ((1 / 2 : ℝ) * t n) :=
      (div_pos_iff_of_pos_right hden).mp hrn.1
    have hfin : ν {z : ℤ | (1 / 2 : ℝ) * t n < (z : ℝ)} ≠ ∞ := by
      intro htop
      have hz : T ((1 / 2 : ℝ) * t n) = 0 := by
        change (ν {z : ℤ | (1 / 2 : ℝ) * t n < (z : ℝ)}).toReal = 0
        rw [htop]
        rfl
      linarith
    rw [translatedStepLaw_real_Ioi_aux]
    calc
      (n : ℝ) * ν.real {z : ℤ | ℓ n - A * c n - γ < (z : ℝ)} ≤
          (n : ℝ) * T ((1 / 2 : ℝ) * t n) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        apply measureReal_mono (h₂ := hfin)
        intro z hz
        exact lt_of_le_of_lt hscale hz
      _ ≤ (n : ℝ) * ((r + 1) * T (t n)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact (div_le_iff₀ hden).mp hrn.2.le
      _ = (r + 1) * ((n : ℝ) * T (t n)) := by ring

end IsLocalRegVaryStepLaw

private theorem exists_abs_tail_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ r : ℝ, R ≤ r →
      ρ.real {x | r < |x|} ≤ ε := by
  let s : ℕ → Set ℝ := fun n => {x | (n : ℝ) < |x|}
  have hs : ∀ n, NullMeasurableSet (s n) ρ := fun n =>
    (measurableSet_lt measurable_const (measurable_id.norm)).nullMeasurableSet
  have hanti : Antitone s := by
    intro m n hmn x hx
    change (m : ℝ) < |x|
    change (n : ℝ) < |x| at hx
    exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hx
  have hinter : ⋂ n, s n = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact (not_lt_of_ge hn.le) (hx n)
  have ht : Tendsto (fun n : ℕ => ρ (s n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ρ) hs hanti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hinter, measure_empty] using h
  have he : ∀ᶠ n : ℕ in atTop, ρ (s n) < ENNReal.ofReal ε :=
    ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨N, fun r hr => ?_⟩
  calc
    ρ.real {x | r < |x|} ≤ ρ.real (s N) :=
      measureReal_mono fun x hx => lt_of_le_of_lt hr hx
    _ ≤ ε := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN N le_rfl).le
      change (ρ (s N)).toReal ≤ ε
      simpa only [ENNReal.toReal_ofReal hε.le] using h

/-- **Predecessor tightness (AL `htight`).** If the sums of `n` iid `ρ`-steps are tight at a
scale `a → ∞`, so are the sums of `n - 1` steps at the same scale `a n`, which is the indexing
of `al_criterion`. Generic in the real step law. -/
theorem tight_pred_of_tight (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {a : ℕ → ℝ}
    (haTop : Tendsto a atTop atTop)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ρ).real {y | A * a n < |∑ i, y i|} ≤ τ) :
    ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ρ).real {y | A * a n < |∑ i, y i|} ≤ τ := by
  intro τ hτ
  obtain ⟨A, hA⟩ := htight (τ / 2) (half_pos hτ)
  let A₀ := max A 0
  obtain ⟨R, hR⟩ := exists_abs_tail_le ρ (half_pos hτ)
  have htail : ∀ᶠ n : ℕ in atTop, ρ.real {x | a n < |x|} ≤ τ / 2 := by
    filter_upwards [haTop.eventually (eventually_ge_atTop R)] with n hn
    exact hR (a n) hn
  refine ⟨A₀ + 1, ?_⟩
  filter_upwards [hA, htail, haTop.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hAn htailn han hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let Rm : Measure (Fin m → ℝ) := Measure.pi fun _ => ρ
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => ρ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  let U : Set (Fin m → ℝ) := {r | (A₀ + 1) * a (m + 1) < |∑ i, r i|}
  let V : Set (ℝ × (Fin m → ℝ)) :=
    {p | A₀ * a (m + 1) < |p.1 + ∑ i, p.2 i|}
  let X : Set (ℝ × (Fin m → ℝ)) := {p | a (m + 1) < |p.1|}
  have hU : MeasurableSet U := measurableSet_lt measurable_const
    ((Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).norm)
  have hV : MeasurableSet V := measurableSet_lt measurable_const
    (measurable_fst.add (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd)).norm
  have hX : MeasurableSet X := measurableSet_lt measurable_const measurable_fst.norm
  have hMP := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) (Fin.last m)
  have hpreV : e ⁻¹' V = {z | A₀ * a (m + 1) < |∑ i, z i|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    simp [e, V, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
      Fin.sum_univ_castSucc, Fin.init_def, add_comm]
  have hVmass : (ρ.prod Rm).real V = P.real {z | A₀ * a (m + 1) < |∑ i, z i|} := by
    rw [← hpreV]
    exact congrArg ENNReal.toReal (hMP.measure_preimage hV.nullMeasurableSet).symm
  have hsub : Set.univ ×ˢ U ⊆ V ∪ X := by
    intro p hp
    by_contra hnot
    have hpV : p ∉ V := fun hp' => hnot (Or.inl hp')
    have hpX : p ∉ X := fun hp' => hnot (Or.inr hp')
    have hsum : |p.1 + ∑ i, p.2 i| ≤ A₀ * a (m + 1) := le_of_not_gt hpV
    have hone : |p.1| ≤ a (m + 1) := le_of_not_gt hpX
    have htri : |∑ i, p.2 i| ≤ |p.1 + ∑ i, p.2 i| + |p.1| := by
      calc
        |∑ i, p.2 i| = |(p.1 + ∑ i, p.2 i) - p.1| := by congr 1; ring
        _ ≤ |p.1 + ∑ i, p.2 i| + |p.1| := abs_sub _ _
    have hA₀ : 0 ≤ A₀ := le_max_right _ _
    have hmiddle : A₀ * a (m + 1) + a (m + 1) = (A₀ + 1) * a (m + 1) := by ring
    exact (not_lt_of_ge (htri.trans (add_le_add hsum hone))) (by
      rw [hmiddle]
      exact hp.2)
  have hXset : X = {x | a (m + 1) < |x|} ×ˢ Set.univ := by
    ext p
    simp [X]
  calc
    Rm.real U = (ρ.prod Rm).real (Set.univ ×ˢ U) := by simp
    _ ≤ (ρ.prod Rm).real (V ∪ X) := measureReal_mono hsub
    _ ≤ (ρ.prod Rm).real V + (ρ.prod Rm).real X := measureReal_union_le _ _
    _ = P.real {z | A₀ * a (m + 1) < |∑ i, z i|} +
        ρ.real {x | a (m + 1) < |x|} := by rw [hVmass, hXset]; simp
    _ ≤ (Measure.pi fun _ : Fin (m + 1) => ρ).real
          {z | A * a (m + 1) < |∑ i, z i|} + τ / 2 := by
      apply add_le_add _ htailn
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      intro z hz
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left A 0) han.le) hz
    _ ≤ τ := by linarith

end

namespace IsLocalRegVaryStepLaw

variable {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}

/-- **Local big jump, linear regime ([Kortchemski2015NongenericTrees] `eq:estimee`).**
For a centred locally regularly varying law (`γ = -E[ν]`), for all `ε, τ > 0`, eventually
`|P(S̄_n ∈ (x, x + 1]) / (n ν̄(x, x + 1]) - 1| ≤ τ` uniformly for `x ≥ ε n`.
[DenisovDiekerShneer2008], §9 treats the non-Gaussian regime (Theorem 9.1 assumes its
non-Gaussian truncated-moment condition), and §8 treats finite variance. The Lean proof here
covers all `θ > 1` independently. This is AL's `h26` at `d n = ε n`. No scale input is needed.
Real quotients use `x / 0 = 0`, but `window_pos` makes the denominator eventually positive;
`integrable` makes `hmean` a genuine finite-mean identity. -/
/- -/
theorem window_sum_ratio_linear [IsProbabilityMeasure ν] (hν : IsLocalRegVaryStepLaw ν θ L)
    {γ : ℝ} (hmean : ∫ z, (z : ℝ) ∂ν = -γ) :
    ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      |(Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  intro ε hε
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (ν.map (fun z : ℤ => (z : ℝ) + γ)))
  let p := (1 + min θ 2) / 2
  have hp : 1 < p := by dsimp [p]; linarith [lt_min hν.one_lt (by norm_num : (1 : ℝ) < 2)]
  have hp2 : p < 2 := by dsimp [p]; linarith [min_le_right θ 2]
  have hpθ : p < θ := by dsimp [p]; linarith [min_le_left θ 2, hν.one_lt]
  have hmom := integrable_positive_rpow_of_local ν (by linarith : 0 < p) (by linarith)
    hν.pos hν.measurable hν.slowlyVarying hν.local_asymp
  let q := θ + 2
  obtain ⟨δ₀, hδ₀, hsmall⟩ := linear_small_max_power ν hν.skipFree hν.integrable hmean
    hp hp2 hmom hε (show 0 < q by dsimp [q]; linarith [hν.one_lt])
  let δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hρ := integrable_translatedStepLaw ν hν.integrable γ
  have hρmean := integral_translatedStepLaw ν hν.integrable hmean
  obtain ⟨c, hc, hcTop, hcn, htight⟩ := exists_weakLaw_tight_scale ρ hρ hρmean
  have hℓ := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have hcℓ : Tendsto (fun n : ℕ => c n / (ε * n)) atTop (𝓝 0) := by
    simpa only [mul_comm ε, div_mul_eq_div_div, zero_div] using hcn.div_const ε
  have hfar := window_comparison γ δ hν.one_lt hν.pos hν.measurable hν.slowlyVarying
    hν.local_asymp (translatedStepLaw_real_Ioc_aux ν γ) hδ (by linarith)
  have hpower := window_power_lower γ hν.one_lt hν.pos hν.measurable hν.slowlyVarying
    hν.local_asymp (translatedStepLaw_real_Ioc_aux ν γ) (q := q) (by dsimp [q]; linarith)
  exact window_ratio_from_small_max ρ hℓ hc hcℓ hδ hδhalf (hν.window_pos γ hℓ)
    (hν.window_ratio γ hℓ hcℓ) (tight_pred_of_tight ρ hcTop htight)
    (by simpa only [mul_assoc] using tendsto_nat_mul_measureReal_Ioi ρ hρ (mul_pos hδ hε))
    hfar (relative_small_max_of_power ρ hℓ (min_le_left _ _) hsmall hpower)

/-- General linear threshold-sequence form of `window_sum_ratio_linear`: an eventual positive
linear lower bound for `d` suffices. The quotient and finite-mean conventions are unchanged. -/
/- -/
theorem window_sum_ratio_linear_of_eventually_ge [IsProbabilityMeasure ν]
    (hν : IsLocalRegVaryStepLaw ν θ L) {γ : ℝ} (hmean : ∫ z, (z : ℝ) ∂ν = -γ)
    {d : ℕ → ℝ}
    (hd : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ d n) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      |(Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (ν.map (fun z : ℤ => (z : ℝ) + γ)))
  exact window_sum_ratio_linear_mono ρ hd (hν.window_sum_ratio_linear hmean)

/-- **Armendáriz–Loulakis, linear regime ([Kortchemski2015NongenericTrees] `thm:AL`,
[ArmendarizLoulakis2011] Thm 1).** Under exact window conditioning on `S̄_n ∈ (x, x + 1]`,
the swap-and-drop residual of the first maximum is within `τ` in total variation of the iid law
of `n - 1` centred steps, eventually and uniformly for `x ≥ ε n`. Instance of `al_criterion`
with `d = ℓ = ε n`. Although `cond` on a null window is the zero measure, the corresponding
ratio theorem at `τ = 1 / 2` and `window_pos` give eventual positive conditioning mass. -/
/- -/
theorem tvDist_swapDrop_linear [IsProbabilityMeasure ν] (hν : IsLocalRegVaryStepLaw ν θ L)
    {γ : ℝ} (hmean : ∫ z, (z : ℝ) ∂ν = -γ) :
    ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
          ν.map (fun z : ℤ => (z : ℝ) + γ))
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => ν.map (fun z : ℤ => (z : ℝ) + γ)) ≤ τ := by
  intro ε hε
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (ν.map (fun z : ℤ => (z : ℝ) + γ)))
  let d : ℕ → ℝ := fun n => ε * n
  have hρ := integrable_translatedStepLaw ν hν.integrable γ
  have hρmean := integral_translatedStepLaw ν hν.integrable hmean
  obtain ⟨c, hc, hcTop, hcn, htight⟩ := exists_weakLaw_tight_scale ρ hρ hρmean
  have hd : Tendsto d atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have hcd : Tendsto (fun n : ℕ => c n / d n) atTop (𝓝 0) := by
    simpa only [d, mul_comm ε, div_mul_eq_div_div, zero_div] using hcn.div_const ε
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < c n / d n := by
    filter_upwards [hc, hd.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact div_pos hn hn'
  have hdc : Tendsto (fun n : ℕ => d n / c n) atTop atTop := by
    have h := (tendsto_nhdsWithin_iff.mpr ⟨hcd, hpos⟩ : Tendsto (fun n => c n / d n)
      atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
    exact h.congr (fun n => inv_div (c n) (d n))
  exact window_tv_from_estimates ρ hc hdc (hν.window_sum_ratio_linear hmean ε hε)
    (hν.window_ratio γ hd hcd) (tight_pred_of_tight ρ hcTop htight)
    (hν.tail_shift γ hd hcd (tendsto_nat_mul_measureReal_Ioi ρ hρ hε))

/-- General linear threshold-sequence form of `tvDist_swapDrop_linear`: an eventual positive
linear lower bound for `d` suffices, with eventual non-null conditioning as above. -/
/- -/
theorem tvDist_swapDrop_linear_of_eventually_ge [IsProbabilityMeasure ν]
    (hν : IsLocalRegVaryStepLaw ν θ L) {γ : ℝ} (hmean : ∫ z, (z : ℝ) ∂ν = -γ)
    {d : ℕ → ℝ}
    (hd : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ d n) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
          ν.map (fun z : ℤ => (z : ℝ) + γ))
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => ν.map (fun z : ℤ => (z : ℝ) + γ)) ≤ τ := by
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (ν.map (fun z : ℤ => (z : ℝ) + γ)))
  exact tvDist_swapDrop_linear_mono ρ hd (hν.tvDist_swapDrop_linear hmean)

private theorem eventual_abs_tail_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ∀ τ > 0, ∀ᶠ r : ℝ in atTop, ρ.real {z | r < |z|} ≤ τ := by
  intro τ hτ
  exact eventually_atTop.mpr (exists_abs_tail_le ρ hτ)

/-- **Local big jump, moderate regime (`1 < θ < 2`).** Let `a → ∞` be a scale at which the
centred sums are tight (`htight`) and locally concentrated (`hconc`:
`P(S̄_n ∈ (x, x + 1]) ≤ C / a n`). If `d n / a n → ∞`, then for every `τ > 0`,
eventually the
window-sum ratio is within `τ` of one uniformly for `x ≥ d n`. The restriction `θ < 2` is
essential: at `θ = 2` the Gaussian LLT defeats every universal threshold. Real quotients
use `x / 0 = 0`, but `window_pos` makes the denominator eventually positive; `integrable` makes
`hmean` a genuine finite-mean identity. -/
/- -/
theorem window_sum_ratio_moderate [IsProbabilityMeasure ν] (hν : IsLocalRegVaryStepLaw ν θ L)
    (hθ2 : θ < 2) {γ : ℝ} (hmean : ∫ z, (z : ℝ) ∂ν = -γ) {a d : ℕ → ℝ}
    (haTop : Tendsto a atTop atTop)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {y | A * a n < |∑ i, y i|} ≤ τ)
    (hconc : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} ≤ C / a n)
    (hd : Tendsto (fun n : ℕ => d n / a n) atTop atTop) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      |(Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (ν.map (fun z : ℤ => (z : ℝ) + γ)))
  have hp := tight_pred_of_tight ρ haTop htight
  have habs := eventual_abs_tail_le ρ
  have htail := translatedStepLaw_real_Ioi_aux ν γ
  have hB := scale_tail_uniform ν ρ haTop htail habs hν.tail_isRegVaryAtTop htight hp
  have hdTop := moderate_threshold_divergent haTop hd
  have had : Tendsto (fun n => a n / d n) atTop (𝓝 0) :=
    hd.inv_tendsto_atTop.congr (fun n => inv_div (d n) (a n))
  have hw := translatedStepLaw_real_Ioc_aux ν γ
  have hfar := window_comparison γ (1 / 16) hν.one_lt hν.pos hν.measurable
    hν.slowlyVarying hν.local_asymp hw (by norm_num) (by norm_num)
  have hcomp := tail_le_mul_window ν γ hν.one_lt hν.pos hν.measurable hν.slowlyVarying
    hν.local_asymp hw
  have hsmall := moderate_small_max_relative ν hν.one_lt hθ2 hν.skipFree hν.integrable hmean
    hν.tail_isRegVaryAtTop haTop hd htight hp (habs (1 / 8) (by norm_num)) hconc hB hcomp
  have hdecay := moderate_tail_decay ν ρ (by linarith [hν.one_lt]) haTop hd htail hB
    (show 0 < (1 / 16 : ℝ) by norm_num)
  refine window_ratio_from_small_max ρ hdTop (haTop.eventually_gt_atTop 0) had
    (show 0 < (1 / 16 : ℝ) by norm_num) (by norm_num) (hν.window_pos γ hdTop)
    (hν.window_ratio γ hdTop had) hp hdecay hfar ?_
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hsmall

/-- **Armendáriz–Loulakis, moderate regime (`1 < θ < 2`).** Same conclusion as
`tvDist_swapDrop_linear`, uniformly for `x ≥ d n`, under the scale inputs of
`window_sum_ratio_moderate`. Instance of `al_criterion` with `d = ℓ = d n`, `c = a`. Although
`cond` on a null window is the zero measure, the corresponding ratio theorem at `τ = 1 / 2` and
`window_pos` give eventual positive conditioning mass. -/
/- -/
theorem tvDist_swapDrop_moderate [IsProbabilityMeasure ν] (hν : IsLocalRegVaryStepLaw ν θ L)
    (hθ2 : θ < 2) {γ : ℝ} (hmean : ∫ z, (z : ℝ) ∂ν = -γ) {a d : ℕ → ℝ}
    (haTop : Tendsto a atTop atTop)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {y | A * a n < |∑ i, y i|} ≤ τ)
    (hconc : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} ≤ C / a n)
    (hd : Tendsto (fun n : ℕ => d n / a n) atTop atTop) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
          ν.map (fun z : ℤ => (z : ℝ) + γ))
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => ν.map (fun z : ℤ => (z : ℝ) + γ)) ≤ τ := by
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (ν.map (fun z : ℤ => (z : ℝ) + γ)))
  have hp := tight_pred_of_tight ρ haTop htight
  have htail := translatedStepLaw_real_Ioi_aux ν γ
  have hB := scale_tail_uniform ν ρ haTop htail (eventual_abs_tail_le ρ)
    hν.tail_isRegVaryAtTop htight hp
  have hdTop := moderate_threshold_divergent haTop hd
  have had : Tendsto (fun n => a n / d n) atTop (𝓝 0) :=
    hd.inv_tendsto_atTop.congr (fun n => inv_div (d n) (a n))
  have ht0 : Tendsto (fun n : ℕ => (n : ℝ) * ρ.real (Set.Ioi (d n))) atTop (𝓝 0) := by
    simpa only [one_mul] using moderate_tail_decay ν ρ (by linarith [hν.one_lt])
      haTop hd htail hB one_pos
  exact window_tv_from_estimates ρ (haTop.eventually_gt_atTop 0) hd
    (hν.window_sum_ratio_moderate hθ2 hmean haTop htight hconc hd)
    (hν.window_ratio γ hdTop had) hp (hν.tail_shift γ hdTop had ht0)

end IsLocalRegVaryStepLaw

end BGW.Probability.OneLargeJump
