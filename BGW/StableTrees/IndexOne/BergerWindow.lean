/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.BergerLocalLimit
public import BGW.StableTrees.IndexOne.ArmendarizLoulakis

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Berger's local limit on translated real windows

This interface supplies condition (2.6) of [ArmendarizLoulakis2011] for a translated index-one
integer step law. It converts the centered integer-atom estimate of [Berger2019], Theorem 2.4,
to the real unit-window estimate in §3, Condition (2.6) of [KortchemskiVetter2025], uniformly
above every fixed positive linear threshold.

The real step law is `translatedStepLaw ν γ = ν.map (fun z : ℤ => (z : ℝ) + γ)`.
Every interval is the left-open, right-closed `Set.Ioc x (x + 1)`. Writing
`b n = truncCentering ν a n`, the implementation uses the exact indices
`z = ⌊x - γ * n⌋ + 1 - ⌊b n⌋` and `u = (z : ℝ) + γ - 1 - x`. Thus the centered real sum
window is the integer endpoint event `∑ i, y i = z + ⌊b n⌋`, while `ν.real {z}` is the
translated step mass of `(x + u, x + u + 1]`. Neither floor may be removed or replaced by a
nearest-integer operation.

The proof directly compares Berger's atom `z` with the target-window atom
`k = ⌊x - γ⌋ + 1`, rather than passing through a bound on `u` by a fixed multiple of
`cauchyALScale`. Their indices differ by `O(|b n + γ*n| + |γ| + 1)`, hence by `o(n)` on the
accepted range, so the compact-ratio atom estimate controls `ν.real {z} / ν.real {k}`.

Quotients use Lean's totalized `r / 0 = 0`. Eventual denominator positivity excludes that junk
value on the accepted asymptotic range; neither theorem asserts global positivity or nonzero
centering.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne

open MeasureTheory Filter
open BGW.Analysis.RegularVariation
open scoped BigOperators Topology

noncomputable section

private lemma eventually_atom_pos_of_local {ν : Measure ℤ} {L : ℝ → ℝ}
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop, 0 < ν.real {(k : ℤ)} := by
  filter_upwards [hlocal.eventually (Ioi_mem_nhds zero_lt_one)] with k hk
  have hne : ν.real {z : ℤ | z = (k : ℤ)} ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hk
    exact lt_irrefl 0 hk
  have hpos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  simpa only [Set.ofPred_eq_eq_singleton] using hpos

private lemma eventually_atom_pos_above {ν : Measure ℤ} {L : ℝ → ℝ}
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {base : ℕ → ℝ} (hbase : Tendsto base atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, base n ≤ (z : ℝ) → 0 < ν.real {z} := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_atom_pos_of_local hlocal)
  filter_upwards [hbase.eventually_ge_atTop (K : ℝ)] with n hn z hz
  have hzK : (K : ℝ) ≤ (z : ℝ) := hn.trans hz
  have hznonneg : 0 ≤ z := by
    have hz0 : (0 : ℝ) ≤ z := (Nat.cast_nonneg K).trans hzK
    exact_mod_cast hz0
  have hzz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznonneg
  have hKn : K ≤ z.toNat := by
    rw [← hzz] at hzK
    exact_mod_cast hzK
  simpa only [hzz] using hK z.toNat hKn

theorem translatedStepLaw_real_Ioc (ν : Measure ℤ) (γ x : ℝ) :
    (translatedStepLaw ν γ).real (Set.Ioc x (x + 1)) =
      ν.real {⌊x - γ⌋ + 1} := by
  unfold translatedStepLaw
  rw [map_measureReal_apply (measurable_of_countable _) measurableSet_Ioc]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_singleton_iff]
  have hlo := Int.floor_le (x - γ)
  have hhi := Int.lt_floor_add_one (x - γ)
  constructor <;> intro h
  · have hlow : ⌊x - γ⌋ < z := Int.floor_lt.mpr (by linarith [h.1])
    have hupp : z - 1 ≤ ⌊x - γ⌋ := Int.le_floor.mpr (by
      push_cast
      linarith [h.2])
    omega
  · subst z
    constructor <;> push_cast <;> linarith

/-- For every positive linear threshold, the translated step mass of `(x,x+1]` is eventually
strictly positive, uniformly for real `x` above that threshold. The window contains exactly one
image of an integer atom; `ε > 0` forces the selected atom index to grow uniformly, and the
local-atom limit makes that atom positive for all large indices. At `ε = 0`, a fixed window can
have zero mass even when every sufficiently large atom is positive. This independently certifies
denominator positivity without using the stronger `h26` interface;
the latter at `τ < 1` also rules out a zero denominator. -/
theorem cauchyAL_window_eventually_pos
    {ν : Measure ℤ} {L : ℝ → ℝ}
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
      0 < (translatedStepLaw ν γ).real (Set.Ioc x (x + 1)) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_atom_pos_of_local hlocal)
  have hlinear : Tendsto (fun n : ℕ => ε * (n : ℝ) - γ) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-γ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  filter_upwards [hlinear.eventually_ge_atTop (K : ℝ)] with n hn x hx
  rw [translatedStepLaw_real_Ioc]
  let z := ⌊x - γ⌋ + 1
  have hzR : (K : ℝ) < (z : ℝ) := by
    have hfloor := Int.lt_floor_add_one (x - γ)
    have hn' : (K : ℝ) ≤ x - γ := by linarith
    dsimp [z]
    push_cast
    linarith
  have hzInt : (K : ℤ) < z := by exact_mod_cast hzR
  have hznonneg : 0 ≤ z := by omega
  have hzz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznonneg
  have hzK : K ≤ z.toNat := by
    rw [← hzz] at hzInt
    exact_mod_cast hzInt.le
  simpa only [hzz] using hK z.toNat hzK


private lemma truncMean_tendsto_of_scale {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun n => truncMean ν (a n)) atTop (𝓝 (∫ z, (z : ℝ) ∂ν)) := by
  let s : ℝ → Set ℤ := fun t => {z : ℤ | |(z : ℝ)| ≤ t}
  have hmono : Monotone s := by
    intro t u htu z hz
    exact hz.trans htu
  have hunion : ⋃ t, s t = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨|(z : ℝ)|, show |(z : ℝ)| ≤ |(z : ℝ)| from le_rfl⟩
  have ht : Tendsto (fun t : ℝ => ∫ z in s t, (z : ℝ) ∂ν) atTop
      (𝓝 (∫ z, (z : ℝ) ∂ν)) := by
    have hlim := tendsto_setIntegral_of_monotone (μ := ν)
      (f := fun z : ℤ => (z : ℝ)) (s := s) (fun _ => MeasurableSet.of_discrete) hmono
      (by simpa only [hunion, integrableOn_univ] using hν.integrable)
    simpa only [hunion, Measure.restrict_univ] using hlim
  have hcomp := ht.comp (hν.tendsto_scale_atTop ha)
  apply hcomp.congr'
  filter_upwards [] with n
  change (∫ z in s (a n), (z : ℝ) ∂ν) = truncMean ν (a n)
  unfold truncMean
  rw [← integral_indicator MeasurableSet.of_discrete]
  rfl

private lemma translated_centering_div_nat {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {γ : ℝ} (hmean : (∫ z, (z : ℝ) ∂ν) = -γ) :
    Tendsto (fun n : ℕ => (truncCentering ν a n + γ * (n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  have ht := (truncMean_tendsto_of_scale hν ha).sub
    (tendsto_const_nhds (x := (∫ z, (z : ℝ) ∂ν)))
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  change truncMean ν (a n) - ∫ z, (z : ℝ) ∂ν =
    (truncCentering ν a n + γ * (n : ℝ)) / (n : ℝ)
  rw [hmean]
  unfold truncCentering
  field_simp [hnR]
  ring


private lemma translatedWindowIndex_error (γ x : ℝ) :
    0 < ((⌊x - γ⌋ + 1 : ℤ) : ℝ) - (x - γ) ∧
      ((⌊x - γ⌋ + 1 : ℤ) : ℝ) - (x - γ) ≤ 1 := by
  have hlo := Int.floor_le (x - γ)
  have hhi := Int.lt_floor_add_one (x - γ)
  push_cast
  constructor <;> linarith

private lemma bergerWindowIndex_error (ν : Measure ℤ) (a : ℕ → ℝ) (γ : ℝ)
    (n : ℕ) (x : ℝ) :
    0 < ((⌊x - γ * (n : ℝ)⌋ + 1 - ⌊truncCentering ν a n⌋ : ℤ) : ℝ) -
        (x - (truncCentering ν a n + γ * (n : ℝ))) ∧
      ((⌊x - γ * (n : ℝ)⌋ + 1 - ⌊truncCentering ν a n⌋ : ℤ) : ℝ) -
        (x - (truncCentering ν a n + γ * (n : ℝ))) < 2 := by
  have hxlo := Int.floor_le (x - γ * (n : ℝ))
  have hxhi := Int.lt_floor_add_one (x - γ * (n : ℝ))
  have hblo := Int.floor_le (truncCentering ν a n)
  have hbhi := Int.lt_floor_add_one (truncCentering ν a n)
  push_cast
  constructor <;> linarith

private lemma ratios_mem_reciprocal {r z k : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hk : 0 < k) (hd : |z - k| ≤ (1 - r) * k) :
    (z / k ∈ Set.Icc r r⁻¹) ∧ (k / z ∈ Set.Icc r r⁻¹) := by
  rw [abs_le] at hd
  have hlow : r * k ≤ z := by nlinarith [hd.1]
  have hz : 0 < z := (mul_pos hr hk).trans_le hlow
  have hupp : r * z ≤ k := by nlinarith [hd.2]
  have hupk : z / k ≤ r⁻¹ := by
    rw [div_le_iff₀ hk, show r⁻¹ * k = k / r by ring]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hupp)
  have hupz : k / z ≤ r⁻¹ := by
    rw [div_le_iff₀ hz, show r⁻¹ * z = z / r by ring]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hlow)
  exact ⟨⟨(le_div_iff₀ hk).mpr hlow, hupk⟩,
    ⟨(le_div_iff₀ hz).mpr hupp, hupz⟩⟩

private lemma translated_pi_sum_window_real (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) (x : ℝ) :
    (Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
        {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} =
      (Measure.pi fun _ : Fin n => ν).real
        {y | ∑ i, y i = (⌊x - γ * (n : ℝ)⌋ + 1 - ⌊truncCentering ν a n⌋) +
          ⌊truncCentering ν a n⌋} := by
  unfold translatedStepLaw
  rw [← Measure.pi_map_pi (fun _ : Fin n => (measurable_of_countable _).aemeasurable)]
  rw [map_measureReal_apply (s := {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc x (x + 1)})
    (measurable_of_countable _) (measurableSet_Ioc.preimage (by fun_prop))]
  have hsum (y : Fin n → ℤ) :
      (∑ i, ((y i : ℝ) + γ)) = ((∑ i, y i : ℤ) : ℝ) + γ * (n : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Int.cast_sum]
    ring
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
  have hlo := Int.floor_le (x - γ * (n : ℝ))
  have hhi := Int.lt_floor_add_one (x - γ * (n : ℝ))
  constructor
  · intro h
    have hlow : ⌊x - γ * (n : ℝ)⌋ < ∑ i, y i := Int.floor_lt.mpr (by
      rw [hsum] at h
      linarith [h.1])
    have hupp : (∑ i, y i) - 1 ≤ ⌊x - γ * (n : ℝ)⌋ := Int.le_floor.mpr (by
      rw [hsum, Int.cast_sum] at h
      push_cast
      linarith [h.2])
    omega
  · intro h
    rw [hsum, h]
    push_cast
    constructor <;> linarith


/-- Directly compares Berger's atom `z` with the target-window atom `k`, in both directions. -/
private lemma translated_atom_comparison {ν : Measure ℤ} {L : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ} {γ : ℝ}
    (hm : Tendsto (fun n : ℕ => (truncCentering ν a n + γ * (n : ℝ)) / (n : ℝ))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
      let z := ⌊x - γ * (n : ℝ)⌋ + 1 - ⌊truncCentering ν a n⌋
      let k := ⌊x - γ⌋ + 1
      0 < ν.real {z} ∧ 0 < ν.real {k} ∧
        (1 - δ) * ν.real {k} ≤ ν.real {z} ∧ ν.real {z} ≤ (1 + δ) * ν.real {k} := by
  let r := 1 - δ / 4
  let base : ℕ → ℝ := fun n => ε / 4 * (n : ℝ)
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hbase : Tendsto base atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hrat := atom_ratio_compact_of_local ν hpos hLmeas hLsv hlocal (s := r⁻¹) hr hbase
    (δ / 4) (by positivity)
  have hatom := eventually_atom_pos_above hlocal hbase
  have hmabs : Tendsto (fun n : ℕ =>
      |(truncCentering ν a n + γ * (n : ℝ)) / (n : ℝ)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hm.abs
  have hlin (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [hrat, hatom,
    hmabs.eventually (Iio_mem_nhds (show 0 < δ * ε / 16 by positivity)),
    (hlin (δ * ε / 16) (by positivity)).eventually_ge_atTop (|γ| + 3),
    (hlin (ε / 4) (by positivity)).eventually_ge_atTop (|γ| + 1),
    eventually_gt_atTop 0] with n hn hnat hm' hconst hgamma hn0 x hx
  dsimp only
  let z := ⌊x - γ * (n : ℝ)⌋ + 1 - ⌊truncCentering ν a n⌋
  let k := ⌊x - γ⌋ + 1
  let m := truncCentering ν a n + γ * (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hm : |m| < δ * ε / 16 * (n : ℝ) := by
    change |m / (n : ℝ)| < δ * ε / 16 at hm'
    rw [abs_div, abs_of_pos hnR, div_lt_iff₀ hnR] at hm'
    exact hm'
  have hkerr := translatedWindowIndex_error γ x
  change 0 < (k : ℝ) - (x - γ) ∧ (k : ℝ) - (x - γ) ≤ 1 at hkerr
  have hzerr := bergerWindowIndex_error ν a γ n x
  change 0 < (z : ℝ) - (x - m) ∧ (z : ℝ) - (x - m) < 2 at hzerr
  have hkStrong : 3 * ε / 4 * (n : ℝ) ≤ (k : ℝ) := by
    have hg : γ ≤ |γ| := le_abs_self γ
    nlinarith [hgamma, hkerr.1]
  have hkbase : base n ≤ (k : ℝ) := by dsimp [base]; nlinarith
  have hd0 : |(z : ℝ) - (k : ℝ)| ≤ |m| + |γ| + 3 := by
    have hmlo := neg_abs_le m
    have hmhi := le_abs_self m
    have hglo := neg_abs_le γ
    have hghi := le_abs_self γ
    rw [abs_le]
    constructor <;> nlinarith [hzerr.1, hzerr.2, hkerr.1, hkerr.2]
  have hdle : |(z : ℝ) - (k : ℝ)| ≤ δ * ε / 8 * (n : ℝ) := by
    nlinarith
  have hprod : δ * ε / 8 * (n : ℝ) ≤ (1 - r) * (k : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hkStrong (show 0 ≤ δ / 4 by positivity)
    have hnonneg : 0 ≤ δ * ε * (n : ℝ) := mul_nonneg (by positivity) (by positivity)
    dsimp [r]
    nlinarith
  have hd : |(z : ℝ) - (k : ℝ)| ≤ (1 - r) * (k : ℝ) := hdle.trans hprod
  have hkpos : 0 < (k : ℝ) := by
    have hn : 0 < 3 * ε / 4 * (n : ℝ) := by positivity
    exact hn.trans_le hkStrong
  have hratio := ratios_mem_reciprocal hr hr1 hkpos hd
  have hrhalf : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hzr : r * (k : ℝ) ≤ (z : ℝ) := by
    rw [abs_le] at hd
    nlinarith [hd.1]
  have hknonneg : 0 ≤ (k : ℝ) := hkpos.le
  have hzbase : base n ≤ (z : ℝ) := by
    calc
      base n ≤ (1 / 2) * (k : ℝ) := by dsimp [base]; nlinarith
      _ ≤ r * (k : ℝ) := mul_le_mul_of_nonneg_right hrhalf hknonneg
      _ ≤ (z : ℝ) := hzr
  have hpz : 0 < ν.real {z} := hnat z hzbase
  have hpk : 0 < ν.real {k} := hnat k hkbase
  have hu : ν.real {z} / ν.real {k} < (r ^ 2)⁻¹ + δ / 4 :=
    hn k z hkbase hratio.1
  have hl : ν.real {k} / ν.real {z} < (r ^ 2)⁻¹ + δ / 4 :=
    hn z k hzbase hratio.2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hU : (r ^ 2)⁻¹ + δ / 4 ≤ 1 + δ := by
    have hrsq : 1 - δ / 2 ≤ r ^ 2 := by dsimp [r]; nlinarith [sq_nonneg δ]
    have hfactor : 0 ≤ 1 + 3 * δ / 4 := by positivity
    have hh := mul_le_mul_of_nonneg_left hrsq hfactor
    have hp : 0 ≤ δ * (2 - 3 * δ) := mul_nonneg hδ.le (by linarith)
    have hdiv : 1 / r ^ 2 ≤ 1 + 3 * δ / 4 := by
      rw [div_le_iff₀ hr2]
      nlinarith
    rw [inv_eq_one_div]
    linarith
  have hu' : ν.real {z} / ν.real {k} < 1 + δ := hu.trans_le hU
  have hl' : ν.real {k} / ν.real {z} < 1 + δ := hl.trans_le hU
  have hu'' : ν.real {z} ≤ (1 + δ) * ν.real {k} :=
    ((div_lt_iff₀ hpk).mp hu').le
  have hl'' : ν.real {k} < (1 + δ) * ν.real {z} := (div_lt_iff₀ hpz).mp hl'
  have hlower : (1 - δ) * ν.real {k} ≤ ν.real {z} := by
    have hh := mul_lt_mul_of_pos_left hl'' (show 0 < 1 - δ by linarith)
    have hcoef : (1 - δ) * (1 + δ) ≤ 1 := by
      rw [show (1 - δ) * (1 + δ) = 1 - δ ^ 2 by ring]
      exact sub_le_self _ (sq_nonneg δ)
    calc
      (1 - δ) * ν.real {k} ≤ (1 - δ) * ((1 + δ) * ν.real {z}) := hh.le
      _ = ((1 - δ) * (1 + δ)) * ν.real {z} := by ring
      _ ≤ 1 * ν.real {z} := mul_le_mul_of_nonneg_right hcoef hpz.le
      _ = ν.real {z} := one_mul _
  exact ⟨hpz, hpk, hlower, hu''⟩


private lemma window_ratio_error {P B D δ τ : ℝ} (hδ : 0 < δ)
    (hδτ : δ ≤ τ / 8) (hδquarter : δ ≤ 1 / 4) (hD : 0 < D)
    (hPlo : (1 - δ) * B ≤ P) (hPhi : P ≤ (1 + δ) * B)
    (hBDlo : (1 - δ) * D ≤ B) (hBDhi : B ≤ (1 + δ) * D) :
    |P / D - 1| ≤ τ := by
  have hδ1 : 0 ≤ 1 - δ := by linarith
  have hlo : (1 - δ) ^ 2 * D ≤ P := by
    calc
      (1 - δ) ^ 2 * D = (1 - δ) * ((1 - δ) * D) := by ring
      _ ≤ (1 - δ) * B := mul_le_mul_of_nonneg_left hBDlo hδ1
      _ ≤ P := hPlo
  have hhi : P ≤ (1 + δ) ^ 2 * D := by
    calc
      P ≤ (1 + δ) * B := hPhi
      _ ≤ (1 + δ) * ((1 + δ) * D) :=
        mul_le_mul_of_nonneg_left hBDhi (by positivity)
      _ = (1 + δ) ^ 2 * D := by ring
  have hprod : 0 ≤ δ * (1 - δ) := mul_nonneg hδ.le hδ1
  have hcl : 1 - τ ≤ (1 - δ) ^ 2 := by nlinarith
  have hcu : (1 + δ) ^ 2 ≤ 1 + τ := by nlinarith
  have hl : 1 - τ ≤ P / D := hcl.trans ((le_div_iff₀ hD).mpr hlo)
  have hu : P / D ≤ 1 + τ := ((div_le_iff₀ hD).mpr hhi).trans hcu
  rw [abs_le]
  constructor <;> linarith

/-- Berger's centered integer local limit implies Armendáriz–Loulakis condition (2.6)
for the real law of `X + γ`, uniformly for `x ≥ ε*n`. Here the numerator is the real mass of
`{y : Fin n → ℝ | ∑ i, y i ∈ (x, x+1]}` under the `n`-fold product of
`translatedStepLaw ν γ`, that is, the law of the sum of `n` independent real steps. The proof
uses Berger's exact floored atom `z = ⌊x - γ*n⌋ + 1 - ⌊truncCentering ν a n⌋` and
compares it directly with the target-window atom `k = ⌊x - γ⌋ + 1`. Local slow variation
controls both directions of that atom comparison; eventual denominator positivity then gives the
quotient estimate. The mean identity is the only translation hypothesis; it is non-vacuous because
`IsIndexOneStepLaw` includes integrability, so the Bochner integral is the true mean.
Subcriticality and the later conditioning endpoint are not needed. The conclusion has exactly
the `Measure.real` form of `al_criterion`'s `h26` premise. -/
theorem cauchyAL_h26
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1})
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {γ : ℝ} (hmean : (∫ z, (z : ℝ) ∂ν) = -γ) :
    ∀ ε : ℝ, 0 < ε → ∀ τ : ℝ, 0 < τ →
      ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
        |(Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
            {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
          ((n : ℝ) * (translatedStepLaw ν γ).real (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  intro ε hε τ hτ
  let δ := min (τ / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδτ : δ ≤ τ / 8 := min_le_left _ _
  have hδquarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδhalf : δ < 1 / 2 := hδquarter.trans_lt (by norm_num)
  obtain ⟨N, R, hberger⟩ := hν.pi_sum_local_limit hpos hLmeas hLsv hlocal hminus ha δ hδ
  have hm := translated_centering_div_nat hν ha hmean
  have hcomp := translated_atom_comparison hpos hLmeas hLsv hlocal hm hε hδ hδhalf
  have hmabs : Tendsto (fun n : ℕ =>
      |(truncCentering ν a n + γ * (n : ℝ)) / (n : ℝ)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hm.abs
  have hRa : Tendsto (fun n : ℕ => R * a n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using (hν.tendsto_scale_div_nat ha).const_mul R
  filter_upwards [eventually_ge_atTop N, hcomp,
    hmabs.eventually (Iio_mem_nhds (half_pos hε)),
    hRa.eventually (Iio_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with
    n hn hc hm' hRa' hn0
  intro x hx
  have hc := hc x hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  let z := ⌊x - γ * (n : ℝ)⌋ + 1 - ⌊truncCentering ν a n⌋
  let k := ⌊x - γ⌋ + 1
  let m := truncCentering ν a n + γ * (n : ℝ)
  dsimp only at hc
  change 0 < ν.real {z} ∧ 0 < ν.real {k} ∧
    (1 - δ) * ν.real {k} ≤ ν.real {z} ∧ ν.real {z} ≤ (1 + δ) * ν.real {k} at hc
  have hm : |m| < ε / 2 * (n : ℝ) := by
    change |m / (n : ℝ)| < ε / 2 at hm'
    rw [abs_div, abs_of_pos hnR, div_lt_iff₀ hnR] at hm'
    exact hm'
  have hRaBound : R * a n < ε / 2 * (n : ℝ) := (div_lt_iff₀ hnR).mp hRa'
  have hzerr := bergerWindowIndex_error ν a γ n x
  change 0 < (z : ℝ) - (x - m) ∧ (z : ℝ) - (x - m) < 2 at hzerr
  have hmle := le_abs_self m
  have hz : R * a n ≤ (z : ℝ) := by nlinarith [hzerr.1]
  have hnum := translated_pi_sum_window_real ν a γ n x
  change (Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
      {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} =
    (Measure.pi fun _ : Fin n => ν).real {y | ∑ i, y i = z + ⌊truncCentering ν a n⌋} at hnum
  have hb := hberger n hn z hz
  rw [← hnum] at hb
  rw [translatedStepLaw_real_Ioc]
  change |(Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
      {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} / ((n : ℝ) * ν.real {k}) - 1| ≤ τ
  have hB : 0 < (n : ℝ) * ν.real {z} := mul_pos hnR hc.1
  have hD : 0 < (n : ℝ) * ν.real {k} := mul_pos hnR hc.2.1
  have hb' := abs_le.mp hb
  have hloRatio : 1 - δ ≤ (Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
      {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} / ((n : ℝ) * ν.real {z}) := by
    linarith [hb'.1]
  have hhiRatio : (Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
      {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} / ((n : ℝ) * ν.real {z}) ≤ 1 + δ := by
    linarith [hb'.2]
  have hPlo : (1 - δ) * ((n : ℝ) * ν.real {z}) ≤
      (Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
        {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} := (le_div_iff₀ hB).mp hloRatio
  have hPhi : (Measure.pi fun _ : Fin n => translatedStepLaw ν γ).real
        {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} ≤ (1 + δ) * ((n : ℝ) * ν.real {z}) :=
    (div_le_iff₀ hB).mp hhiRatio
  have hBDlo : (1 - δ) * ((n : ℝ) * ν.real {k}) ≤ (n : ℝ) * ν.real {z} := by
    calc
      _ = (n : ℝ) * ((1 - δ) * ν.real {k}) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc.2.2.1 hnR.le
  have hBDhi : (n : ℝ) * ν.real {z} ≤ (1 + δ) * ((n : ℝ) * ν.real {k}) := by
    calc
      _ ≤ (n : ℝ) * ((1 + δ) * ν.real {k}) :=
        mul_le_mul_of_nonneg_left hc.2.2.2 hnR.le
      _ = _ := by ring
  exact window_ratio_error hδ hδτ hδquarter hD hPlo hPhi hBDlo hBDhi

end

end BGW.StableTrees.IndexOne
