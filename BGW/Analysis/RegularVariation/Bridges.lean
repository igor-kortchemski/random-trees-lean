/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Consequences
public import BGW.Analysis.RegularVariation.SlowVariation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Conversions between regular variation predicates

Function and sequence ratio limits are related by sampling, natural-floor interpolation,
and extraction of the power factor.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BGW.Analysis.RegularVariation

/-- The function `x ↦ a_{⌊x⌋} / x^ρ` used in 1.10(ii) is measurable (a measurability
side-condition of 1.7 for `h`). -/
theorem measurable_floor_ratio (a : ℕ → ℝ) (ρ : ℝ) :
    Measurable (fun x : ℝ => a ⌊x⌋₊ / x ^ ρ) :=
  (measurable_from_top.comp Nat.measurable_floor).div (measurable_id.pow_const ρ)

/-- Index-zero regular variation is slow variation. -/
theorem slowlyVarying_iff_isRegVaryAtTop_zero (ℓ : ℝ → ℝ) :
    SlowlyVarying ℓ ↔ IsRegVaryAtTop ℓ 0 := by
  simp only [SlowlyVarying, IsRegVaryAtTop, Real.rpow_zero]

/-- For a monotone sequence positive at every `n ≥ 1`, the natural-floor step function
`x ↦ a ⌊x⌋₊` is regularly varying of index `ρ` if and only if the sequence is. -/
theorem isRegVaryAtTop_floor_iff_regularlyVaryingSeq {a : ℕ → ℝ} {ρ : ℝ} (hmono : Monotone a)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < a n) :
    IsRegVaryAtTop (fun x : ℝ => a ⌊x⌋₊) ρ ↔ RegularlyVaryingSeq ρ a := by
  constructor
  · intro h c hc
    simpa only [Function.comp_def, Nat.floor_natCast] using
      (h c hc).comp tendsto_natCast_atTop_atTop
  · intro hrv c hc
    have f1 : Tendsto (fun n : ℕ => a ⌊c * n⌋₊ / a n) atTop (𝓝 (c ^ ρ)) := hrv c hc
    have f2 : Tendsto (fun n : ℕ => a ⌊c * (n + 1 : ℕ)⌋₊ / a n) atTop (𝓝 (c ^ ρ)) := by
      apply hrv.tendsto_ratio_of_tendsto_div hmono hpos hc
      have g1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop
      have g2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
        have : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with n hn
        push_cast; field_simp
      have g3 := (g1.comp (tendsto_add_atTop_nat 1)).mul g2
      rw [mul_one] at g3
      refine g3.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp only [Function.comp]
      have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hfl := tendsto_nat_floor_atTop (α := ℝ)
    have hratio : Tendsto (fun x : ℝ => a ⌊c * x⌋₊ / a ⌊x⌋₊) atTop (𝓝 (c ^ ρ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (f1.comp hfl) (f2.comp hfl) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
        simp only [Function.comp]
        apply div_le_div_of_nonneg_right _ (hpos _ hn).le
        apply hmono
        apply Nat.floor_le_floor
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hc.le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
        simp only [Function.comp]
        apply div_le_div_of_nonneg_right _ (hpos _ hn).le
        apply hmono
        apply Nat.floor_le_floor
        apply mul_le_mul_of_nonneg_left _ hc.le
        push_cast
        exact (Nat.lt_floor_add_one x).le
    exact hratio

/-- Sampling at the integers: a function regularly varying of index `ρ`, positive on `(0, ∞)` and
monotone or antitone there, gives a regularly varying sequence `n ↦ f n`.
In the antitone case the sampled sequence is antitone on the positive integers. -/
theorem IsRegVaryAtTop.regularlyVaryingSeq {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegVaryAtTop f ρ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < f x) (hmono : MonotoneOn f (Ioi 0) ∨ AntitoneOn f (Ioi 0)) :
    RegularlyVaryingSeq ρ (fun n : ℕ => f n) := by
  intro c hc
  have hcont : Tendsto (fun x : ℝ => x ^ ρ) (𝓝 c) (𝓝 (c ^ ρ)) :=
    (Real.continuousAt_rpow_const c ρ (Or.inl hc.ne')).tendsto
  have hk : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro l hl
    have hd : ∀ᶠ x in 𝓝[<] c, l < x ^ ρ :=
      (hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hl)
    have he : ∀ᶠ x in 𝓝[>] c, l < x ^ ρ :=
      (hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hl)
    have hdpos : ∀ᶠ x in 𝓝[<] c, 0 < x :=
      nhdsWithin_le_nhds (lt_mem_nhds hc)
    obtain ⟨d, hdlim, hd0, hdc⟩ :=
      (hd.and (hdpos.and
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] c, x < c))).exists
    obtain ⟨e, helim, hce⟩ :=
      (he.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] c, c < x)).exists
    have he0 : 0 < e := hc.trans hce
    have hdlim' := ((hf d hd0).comp tendsto_natCast_atTop_atTop).eventually
      (lt_mem_nhds hdlim)
    have helim' := ((hf e he0).comp tendsto_natCast_atTop_atTop).eventually
      (lt_mem_nhds helim)
    filter_upwards [hdlim', helim', hk.eventually (lt_mem_nhds hdc),
      hk.eventually (gt_mem_nhds hce), eventually_ge_atTop 1] with n hd' he' hdn hne hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hdn' : d * n < (⌊c * n⌋₊ : ℝ) := (lt_div_iff₀ hn0).mp hdn
    have hne' : (⌊c * n⌋₊ : ℝ) < e * n := (div_lt_iff₀ hn0).mp hne
    have hk0 : 0 < (⌊c * n⌋₊ : ℝ) := (mul_pos hd0 hn0).trans hdn'
    have hfn := (hpos n hn0).le
    rcases hmono with hm | hm
    · exact hd'.trans_le (div_le_div_of_nonneg_right
        (hm (mul_pos hd0 hn0) hk0 hdn'.le) hfn)
    · exact he'.trans_le (div_le_div_of_nonneg_right
        (hm hk0 (mul_pos he0 hn0) hne'.le) hfn)
  · intro u hu
    have hd : ∀ᶠ x in 𝓝[<] c, x ^ ρ < u :=
      (hcont.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hu)
    have he : ∀ᶠ x in 𝓝[>] c, x ^ ρ < u :=
      (hcont.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hu)
    have hdpos : ∀ᶠ x in 𝓝[<] c, 0 < x :=
      nhdsWithin_le_nhds (lt_mem_nhds hc)
    obtain ⟨d, hdlim, hd0, hdc⟩ :=
      (hd.and (hdpos.and
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] c, x < c))).exists
    obtain ⟨e, helim, hce⟩ :=
      (he.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] c, c < x)).exists
    have he0 : 0 < e := hc.trans hce
    have hdlim' := ((hf d hd0).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hdlim)
    have helim' := ((hf e he0).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds helim)
    filter_upwards [hdlim', helim', hk.eventually (lt_mem_nhds hdc),
      hk.eventually (gt_mem_nhds hce), eventually_ge_atTop 1] with n hd' he' hdn hne hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hdn' : d * n < (⌊c * n⌋₊ : ℝ) := (lt_div_iff₀ hn0).mp hdn
    have hne' : (⌊c * n⌋₊ : ℝ) < e * n := (div_lt_iff₀ hn0).mp hne
    have hk0 : 0 < (⌊c * n⌋₊ : ℝ) := (mul_pos hd0 hn0).trans hdn'
    have hfn := (hpos n hn0).le
    rcases hmono with hm | hm
    · exact (div_le_div_of_nonneg_right
        (hm hk0 (mul_pos he0 hn0) hne'.le) hfn).trans_lt he'
    · exact (div_le_div_of_nonneg_right
        (hm (mul_pos hd0 hn0) hk0 hdn'.le) hfn).trans_lt hd'

/-- The slowly varying part of a monotone regularly varying sequence: `x ↦ a ⌊x⌋₊ / x ^ ρ` is
slowly varying. This is the general form of `BGW.StableTrees.Scalar.slowlyVarying`. -/
theorem RegularlyVaryingSeq.slowlyVarying_floor_div_rpow {a : ℕ → ℝ} {ρ : ℝ}
    (h : RegularlyVaryingSeq ρ a) (hmono : Monotone a) (hpos : ∀ n : ℕ, 1 ≤ n → 0 < a n) :
    SlowlyVarying (fun x : ℝ => a ⌊x⌋₊ / x ^ ρ) := by
  intro c hc
  have hratio := (isRegVaryAtTop_floor_iff_regularlyVaryingSeq hmono hpos).mpr h c hc
  have hfin := hratio.mul_const (c ^ (-ρ))
  rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have ha := (hpos _ hn).ne'
  rw [Real.mul_rpow hc.le hx0.le, Real.rpow_neg hc.le]
  have h1 : (0 : ℝ) < c ^ ρ := Real.rpow_pos_of_pos hc _
  have h2 : (0 : ℝ) < x ^ ρ := Real.rpow_pos_of_pos hx0 _
  field_simp

end BGW.Analysis.RegularVariation
