/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.KaramataTransforms

import BGW.Analysis.RegularVariation.GeneratingTauberianAbelianAux
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope
import BGW.Analysis.RegularVariation.GeneratingTauberianSeriesAux
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Generating-function Tauberian theorems

Discrete measures associated with ordinary generating functions, evaluated at the base
`1 - 1 / max 1 x`. Their cumulative mass and Laplace transform identify partial sums and
power series.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace BGW.Analysis.RegularVariation

/-- The generating-function base `1 - 1 / max 1 x`. Evaluating a power series at
`generatingBase x` is the discrete analogue of a Laplace transform at `1 / x`; the base lies in
`[0, 1)` for every real `x` and is zero for `x ≤ 1`. -/
noncomputable def generatingBase (x : ℝ) : ℝ :=
  1 - (max 1 x)⁻¹

/-- The generating-function base lies in `[0, 1)`. -/
theorem generatingBase_mem_Ico (x : ℝ) : generatingBase x ∈ Set.Ico (0 : ℝ) 1 := by
  have hmax : 0 < max (1 : ℝ) x := zero_lt_one.trans_le (le_max_left 1 x)
  constructor
  · exact sub_nonneg.2 (inv_le_one_of_one_le₀ (le_max_left 1 x))
  · have hinv : 0 < (max (1 : ℝ) x)⁻¹ := inv_pos.2 hmax
    dsimp [generatingBase]
    linarith

/-- The generating-function base vanishes at and below one. -/
theorem generatingBase_of_le_one {x : ℝ} (hx : x ≤ 1) : generatingBase x = 0 := by
  simp [generatingBase, max_eq_left hx]

/-- The scale recovered from the generating-function base: `1 / (1 - generatingBase x)` is
`max 1 x`. -/
theorem inv_one_sub_generatingBase (x : ℝ) : (1 - generatingBase x)⁻¹ = max 1 x := by
  simp [generatingBase]

/-- The discrete measure on `ℝ` with mass `ENNReal.ofReal (a n)` at each natural number `n`.
Negative coefficients are truncated to mass zero; the theorems below assume `0 ≤ a n`.
The total mass is infinite when the sum of the positive parts `∑ (aₙ)⁺` diverges; for example,
`a ≡ -1` yields the zero measure. -/
noncomputable def seriesMeasure (a : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (a n) • Measure.dirac (n : ℝ)

/-- Every bounded set carries finitely many atoms of `seriesMeasure a`. -/
instance isLocallyFiniteMeasure_seriesMeasure (a : ℕ → ℝ) :
    IsLocallyFiniteMeasure (seriesMeasure a) := by
  refine ⟨fun x => ⟨Set.Icc (x - 1) (x + 1),
    Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
  rw [seriesMeasure, Measure.sum_apply _ measurableSet_Icc, tsum_eq_sum (s := Finset.range N)]
  · exact ENNReal.sum_lt_top.2 fun n _ => by
      simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply,
        Set.indicator_apply]
      split_ifs <;> simp
  · intro n hn
    have hnN : N ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    have hxn : x + 1 < (n : ℝ) := hN.trans_le (by exact_mod_cast hnN)
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
      Set.mem_Icc]
    split_ifs with hmem
    · simp only [Pi.one_apply, mul_one]
      linarith [hmem.2]
    · simp

/-- The cumulative mass of `seriesMeasure a` on `[0, x]` is the partial sum of `a` up to
`⌊x⌋₊`, for nonnegative `a` and `x ≥ 0`. -/
theorem cumulative_seriesMeasure {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x : ℝ}
    (hx : 0 ≤ x) :
    KaramataTransforms.cumulative (seriesMeasure a) x =
      ∑ k ∈ Finset.range (⌊x⌋₊ + 1), a k := by
  rw [KaramataTransforms.cumulative, seriesMeasure, measureReal_def,
    Measure.sum_apply _ measurableSet_Icc, ENNReal.tsum_toReal_eq]
  · have hterm (n : ℕ) :
        ((ENNReal.ofReal (a n) • Measure.dirac (n : ℝ)) (Set.Icc 0 x)).toReal =
          if (n : ℝ) ≤ x then a n else 0 := by
      simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
        Set.mem_Icc, Nat.cast_nonneg, true_and]
      split_ifs with hnx
      · simp [ENNReal.toReal_ofReal (ha n)]
      · simp
    rw [tsum_congr hterm, tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      have hnle : n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn
      have hcast : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnle
      have hnx : (n : ℝ) ≤ x := hcast.trans (Nat.floor_le hx)
      simp [hnx]
    · intro n hn
      have hnle : ⌊x⌋₊ + 1 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
      have hcast : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnle
      have hcast' : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hcast
      have hxn : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le hcast'
      simp [not_le.mpr hxn]
  · intro n
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply]
    split_ifs <;> simp

private theorem restrict_seriesMeasure_Ici (a : ℕ → ℝ) :
    (seriesMeasure a).restrict (Set.Ici 0) = seriesMeasure a := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change Measure.sum (fun n : ℕ => ENNReal.ofReal (a n) • Measure.dirac (n : ℝ))
    {x : ℝ | ¬0 ≤ x} = 0
  have heq : {x : ℝ | ¬0 ≤ x} = Set.Iio 0 := by ext; simp
  rw [heq, Measure.sum_apply _ measurableSet_Iio]
  simp

/-- The Laplace–Stieltjes transform of `seriesMeasure a` is the power series of `a` at `e^{-s}`,
for nonnegative `a` and every real `s`. Both sides are totalized: when `∑ aₙ e^{-s n}`
diverges, the integrand is not integrable and both sides are zero. -/
theorem laplace_seriesMeasure {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (s : ℝ) :
    KaramataTransforms.laplace (seriesMeasure a) s = ∑' n : ℕ, a n * Real.exp (-s * n) := by
  rw [KaramataTransforms.laplace, restrict_seriesMeasure_Ici, seriesMeasure,
    integral_sum_dirac (fun n => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro n
  rw [ENNReal.toReal_ofReal (ha n), smul_eq_mul]


private theorem generatingBase_mono : Monotone generatingBase := by
  intro x y hxy
  dsimp [generatingBase]
  have hpos : 0 < max (1 : ℝ) x := zero_lt_one.trans_le (le_max_left 1 x)
  have hmax : max (1 : ℝ) x ≤ max 1 y := max_le_max le_rfl hxy
  simpa only [one_div] using sub_le_sub_left (one_div_le_one_div_of_le hpos hmax) 1


private theorem eventually_pos_generating {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ) :
    ∀ᶠ x in atTop, 0 < ∑' n : ℕ, a n * generatingBase x ^ n := by
  have ht := hF 1 one_pos
  simp only [one_mul, Real.one_rpow] at ht
  have hne := ht.eventually_ne one_ne_zero
  filter_upwards [hne] with x hx
  have hnonneg : 0 ≤ ∑' n : ℕ, a n * generatingBase x ^ n :=
    tsum_nonneg fun n => mul_nonneg (ha n)
      (pow_nonneg (generatingBase_mem_Ico x).1 _)
  exact hnonneg.lt_of_ne' fun hz => hx (by simp [hz])

private theorem summable_generating {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ)
    (x : ℝ) : Summable (fun n : ℕ => a n * generatingBase x ^ n) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (eventually_pos_generating ha hF)
  let y := max x X
  have hyX : X ≤ y := le_max_right _ _
  have hy : 0 < ∑' n : ℕ, a n * generatingBase y ^ n := hX y hyX
  have hsy : Summable (fun n : ℕ => a n * generatingBase y ^ n) := by
    by_contra hs
    rw [tsum_eq_zero_of_not_summable hs] at hy
    exact (lt_irrefl 0 hy).elim
  apply Summable.of_nonneg_of_le
    (f := fun n : ℕ => a n * generatingBase y ^ n)
    (g := fun n : ℕ => a n * generatingBase x ^ n)
    (fun n => mul_nonneg (ha n) (pow_nonneg (generatingBase_mem_Ico x).1 _))
    (fun n => ?_) hsy
  have hbase : generatingBase x ≤ generatingBase y := generatingBase_mono (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (generatingBase_mem_Ico x).1 hbase _) (ha n)

private theorem monotone_generating {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ) :
    Monotone (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) := by
  intro x y hxy
  apply Summable.tsum_le_tsum _ (summable_generating ha hF x) (summable_generating ha hF y)
  intro n
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (generatingBase_mem_Ico x).1 (generatingBase_mono hxy) _) (ha n)

private theorem nonneg_index_of_generating_reg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ) :
    0 ≤ ρ := by
  have hmono := monotone_generating ha hF
  have hpos := eventually_pos_generating ha hF
  have hratio := hF 2 (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop,
      1 ≤ (∑' n : ℕ, a n * generatingBase (2 * x) ^ n) /
        (∑' n : ℕ, a n * generatingBase x ^ n) := by
    filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with x hp hx
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using hmono (by nlinarith : x ≤ 2 * x)
  have hone : (1 : ℝ) ≤ 2 ^ ρ := ge_of_tendsto hratio hev
  by_contra hn
  have hlt : (2 : ℝ) ^ ρ < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (lt_of_not_ge hn)
  linarith

private theorem tendsto_div_of_ratio_one {F y : ℝ → ℝ} (hmono : Monotone F)
    (hpos : ∀ᶠ x in atTop, 0 < F x) {ρ : ℝ} (hreg : IsRegVaryAtTop F ρ)
    (hy : Tendsto (fun x => y x / x) atTop (𝓝 1)) :
    Tendsto (fun x => F (y x) / F x) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hccont : Tendsto (fun c : ℝ => c ^ ρ) (𝓝[<] 1) (𝓝 1) := by
      simpa using (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ c in 𝓝[<] (1 : ℝ), a < c ^ ρ :=
      hccont.eventually (lt_mem_nhds ha)
    have hevpos : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hclt : ∀ᶠ c in 𝓝[<] (1 : ℝ), c < 1 := self_mem_nhdsWithin
    obtain ⟨c, hc1, hcpos, hac⟩ := (hclt.and (hevpos.and hev)).exists
    let r := (a + c ^ ρ) / 2
    have har : a < r := by dsimp [r]; linarith
    have hrc : r < c ^ ρ := by dsimp [r]; linarith
    have hclim := (hreg c hcpos).eventually (lt_mem_nhds hrc)
    have hylow := hy.eventually (lt_mem_nhds hc1)
    filter_upwards [hclim, hylow, hpos, eventually_gt_atTop (0 : ℝ)] with x hx hyx hp hx0
    have hle : F (c * x) ≤ F (y x) := hmono ((lt_div_iff₀ hx0).1 hyx).le
    exact har.trans (hx.trans_le (div_le_div_of_nonneg_right hle hp.le))
  · intro b hb
    have hccont : Tendsto (fun c : ℝ => c ^ ρ) (𝓝[>] 1) (𝓝 1) := by
      simpa using (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), c ^ ρ < b :=
      hccont.eventually (gt_mem_nhds hb)
    have hevpos : ∀ᶠ c in 𝓝[>] (1 : ℝ), 0 < c :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hcgt : ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c := self_mem_nhdsWithin
    obtain ⟨c, hc1, hcpos, hcb⟩ := (hcgt.and (hevpos.and hev)).exists
    let r := (c ^ ρ + b) / 2
    have hcr : c ^ ρ < r := by dsimp [r]; linarith
    have hrb : r < b := by dsimp [r]; linarith
    have hclim := (hreg c hcpos).eventually (gt_mem_nhds hcr)
    have hyhigh := hy.eventually (gt_mem_nhds hc1)
    filter_upwards [hclim, hyhigh, hpos, eventually_gt_atTop (0 : ℝ)] with x hx hyx hp hx0
    have hle : F (y x) ≤ F (c * x) := hmono ((div_lt_iff₀ hx0).1 hyx).le
    exact (div_le_div_of_nonneg_right hle hp.le).trans_lt (hx.trans hrb)

private theorem tendsto_mul_one_sub_exp :
    Tendsto (fun x : ℝ => x * (1 - Real.exp (-1 / x))) atTop (𝓝 1) := by
  have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero_left
  simp only [Real.exp_zero, zero_add, smul_eq_mul] at hd
  have hmap : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.2
    have ht0 : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).neg
    refine ⟨ht0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact neg_lt_zero.mpr (inv_pos.mpr hx)
  have hlim := hd.comp hmap
  apply hlim.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply]
  field_simp
  ring

private theorem tendsto_exp_scale_div :
    Tendsto (fun x : ℝ => ((1 - Real.exp (-1 / x))⁻¹) / x) atTop (𝓝 1) := by
  have hlim := tendsto_mul_one_sub_exp.inv₀ one_ne_zero
  rw [inv_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hexp : Real.exp (-1 / x) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      simpa only [neg_div] using neg_lt_zero.mpr (one_div_pos.mpr hx))
  have hd : 1 - Real.exp (-1 / x) ≠ 0 := by linarith
  field_simp

private theorem generatingBase_one_sub_exp_inv {x : ℝ} (hx : 0 < x) :
    generatingBase (1 - Real.exp (-1 / x))⁻¹ = Real.exp (-1 / x) := by
  have hexp : Real.exp (-1 / x) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      simpa only [neg_div] using neg_lt_zero.mpr (one_div_pos.mpr hx))
  have hd0 : 0 < 1 - Real.exp (-1 / x) := by linarith
  have hd1 : 1 - Real.exp (-1 / x) < 1 := by linarith [Real.exp_pos (-1 / x)]
  have hy : (1 : ℝ) ≤ (1 - Real.exp (-1 / x))⁻¹ := (one_le_inv₀ hd0).2 hd1.le
  rw [generatingBase, max_eq_right hy, inv_inv]
  ring

private theorem laplace_eq_generating_exp_scale {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {x : ℝ} (hx : 0 < x) :
    KaramataTransforms.laplace (seriesMeasure a) (1 / x) =
      ∑' n : ℕ, a n * generatingBase (1 - Real.exp (-1 / x))⁻¹ ^ n := by
  have hbase := generatingBase_one_sub_exp_inv hx
  rw [laplace_seriesMeasure ha]
  apply tsum_congr
  intro n
  rw [hbase, ← Real.exp_nat_mul]
  congr 2
  ring

private theorem tendsto_laplace_div_generating {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ) :
    Tendsto (fun x : ℝ => KaramataTransforms.laplace (seriesMeasure a) (1 / x) /
      (∑' n : ℕ, a n * generatingBase x ^ n)) atTop (𝓝 1) := by
  have hlim := tendsto_div_of_ratio_one (monotone_generating ha hF)
    (eventually_pos_generating ha hF) hF tendsto_exp_scale_div
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← laplace_eq_generating_exp_scale ha hx]


private theorem integrable_laplace_of_generating_reg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {ρ : ℝ} (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => Real.exp (-s * y)) (Set.Ici 0) (seriesMeasure a) := by
  have hx : 0 < 1 / s := one_div_pos.mpr hs
  have hsum := summable_generating ha hF (1 - Real.exp (-1 / (1 / s)))⁻¹
  have heq : (fun n : ℕ => a n * generatingBase (1 - Real.exp (-1 / (1 / s)))⁻¹ ^ n) =
      (fun n : ℕ => a n * Real.exp (-s * n)) := by
    funext n
    rw [generatingBase_one_sub_exp_inv hx, ← Real.exp_nat_mul]
    congr 2
    field_simp
  rw [heq] at hsum
  rw [IntegrableOn, restrict_seriesMeasure_Ici, seriesMeasure]
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (ha _), Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using hsum

/-- **Karamata's Tauberian theorem for power series.** If `a` is nonnegative and its generating
function `F x = ∑ aₙ (generatingBase x)ⁿ` is regularly varying of index `ρ`, then
`∑_{k ≤ n} a k ∼ F n / Γ(1 + ρ)`. Regular variation of `F` forces summability on `[0, 1)`
and `ρ ≥ 0`. See [BinghamGoldieTeugels1989], Corollary 1.7.3. -/
theorem tendsto_sum_range_div_generating {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), a k) /
      ((∑' k : ℕ, a k * generatingBase n ^ k) / Real.Gamma (1 + ρ))) atTop (𝓝 1) := by
  have hρ : 0 ≤ ρ := nonneg_index_of_generating_reg ha hF
  have hreg : KaramataTransforms.RegularlyVarying
      (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ :=
    ⟨eventually_pos_generating ha hF, hF⟩
  have hlapreg := hreg.of_ratio zero_lt_one (tendsto_laplace_div_generating ha hF)
  have hlapreg0 : KaramataTransforms.RegularlyVaryingAtZero
      (KaramataTransforms.laplace (seriesMeasure a)) (-ρ) := by
    simpa only [KaramataTransforms.RegularlyVaryingAtZero, neg_neg] using hlapreg
  have hfinite : ∀ s : ℝ, 0 < s → IntegrableOn (fun y : ℝ => Real.exp (-s * y))
      (Set.Ici 0) (seriesMeasure a) := fun _ hs =>
    integrable_laplace_of_generating_reg ha hF hs
  have ht := KaramataTransforms.laplace_tauberian_ratio (seriesMeasure a) hρ hfinite
    hlapreg0
  have htN := ht.comp tendsto_natCast_atTop_atTop
  have hratio := (tendsto_laplace_div_generating ha hF).comp tendsto_natCast_atTop_atTop
  have hposN := tendsto_natCast_atTop_atTop.eventually (eventually_pos_generating ha hF)
  have hlapPosN := tendsto_natCast_atTop_atTop.eventually hlapreg.1
  have hG : Real.Gamma (1 + ρ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hlim := (htN.mul hratio).mul_const (Real.Gamma (1 + ρ))
  rw [show (1 / Real.Gamma (1 + ρ) * 1) * Real.Gamma (1 + ρ) = 1 by
    field_simp] at hlim
  apply hlim.congr'
  filter_upwards [hposN, hlapPosN] with n hFn hLn
  simp only [Function.comp_apply]
  rw [cumulative_seriesMeasure ha (Nat.cast_nonneg n), Nat.floor_natCast]
  field_simp


private theorem tendsto_generating_floor_div {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ c : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ)
    (hc : 0 < c) :
    Tendsto (fun n : ℕ => (∑' k : ℕ, a k * generatingBase ⌊c * n⌋₊ ^ k) /
      (∑' k : ℕ, a k * generatingBase n ^ k)) atTop (𝓝 (c ^ ρ)) := by
  have hmap : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hcomp := (tendsto_div_of_ratio_one (monotone_generating ha hF)
    (eventually_pos_generating ha hF) hF tendsto_nat_floor_div_atTop).comp hmap
  have hscale := (hF c hc).comp tendsto_natCast_atTop_atTop
  have hlim := hcomp.mul hscale
  rw [one_mul] at hlim
  apply hlim.congr'
  have hposN := tendsto_natCast_atTop_atTop.eventually (eventually_pos_generating ha hF)
  have hposCN := hmap.eventually (eventually_pos_generating ha hF)
  filter_upwards [hposN, hposCN] with n hn hcn
  simp only [Function.comp_apply]
  field_simp

private theorem tendsto_sum_range_div_generating_unnormalized {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) {ρ : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), a k) /
      (∑' k : ℕ, a k * generatingBase n ^ k)) atTop (𝓝 (1 / Real.Gamma (1 + ρ))) := by
  have hlim := (tendsto_sum_range_div_generating ha hF).mul_const
    (1 / Real.Gamma (1 + ρ))
  rw [one_mul] at hlim
  apply hlim.congr'
  filter_upwards [] with n
  have hG : Real.Gamma (1 + ρ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [nonneg_index_of_generating_reg ha hF])).ne'
  field_simp

private theorem tendsto_sum_range_floor_div_generating {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) {ρ c : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ)
    (hc : 0 < c) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (⌊c * n⌋₊ + 1), a k) /
      (∑' k : ℕ, a k * generatingBase n ^ k)) atTop
      (𝓝 (c ^ ρ / Real.Gamma (1 + ρ))) := by
  have hcomp := (tendsto_sum_range_div_generating_unnormalized ha hF).comp
    (tendsto_nat_floor_mul_atTop c hc)
  have hlim := hcomp.mul (tendsto_generating_floor_div ha hF hc)
  rw [show 1 / Real.Gamma (1 + ρ) * c ^ ρ = c ^ ρ / Real.Gamma (1 + ρ) by ring] at hlim
  apply hlim.congr'
  have hposFloor := (tendsto_nat_floor_mul_atTop c hc).eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_pos_generating ha hF))
  filter_upwards [hposFloor] with n hn
  simp only [Function.comp_apply]
  field_simp


private theorem interval_lower_bound {b : ℕ → ℝ} (hanti : Antitone b) {m n : ℕ}
    (hnm : n < m) (hn : 0 < n) {F : ℝ} (hF : 0 < F) :
    ((∑ k ∈ Finset.range (m + 1), b k) - ∑ k ∈ Finset.range (n + 1), b k) / F *
      ((n : ℝ) / ((m : ℝ) - n)) ≤ (n : ℝ) * b n / F := by
  have hdiff : (∑ k ∈ Finset.range (m + 1), b k) - ∑ k ∈ Finset.range (n + 1), b k =
      ∑ k ∈ Finset.Ico (n + 1) (m + 1), b k :=
    (Finset.sum_Ico_eq_sub b (Nat.add_le_add_right hnm.le 1)).symm
  have hbound : (∑ k ∈ Finset.range (m + 1), b k) -
      ∑ k ∈ Finset.range (n + 1), b k ≤ ((m - n : ℕ) : ℝ) * b n := by
    rw [hdiff]
    calc
      _ ≤ ∑ _k ∈ Finset.Ico (n + 1) (m + 1), b n := by
        apply Finset.sum_le_sum
        intro k hk
        exact hanti ((Nat.le_succ n).trans (Finset.mem_Ico.1 hk).1)
      _ = ((m - n : ℕ) : ℝ) * b n := by
        simp [nsmul_eq_mul, show m + 1 - (n + 1) = m - n by omega]
  rw [Nat.cast_sub hnm.le] at hbound
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : (0 : ℝ) < (m : ℝ) - n := sub_pos.mpr (by exact_mod_cast hnm)
  calc
    _ = ((n : ℝ) / ((m : ℝ) - n)) *
        (((∑ k ∈ Finset.range (m + 1), b k) - ∑ k ∈ Finset.range (n + 1), b k) / F) := by
      ring
    _ ≤ ((n : ℝ) / ((m : ℝ) - n)) * ((((m : ℝ) - n) * b n) / F) := by
      gcongr
    _ = (n : ℝ) * b n / F := by field_simp

private theorem interval_upper_bound {b : ℕ → ℝ} (hanti : Antitone b) {m n : ℕ}
    (hmn : m < n) (hn : 0 < n) {F : ℝ} (hF : 0 < F) :
    (n : ℝ) * b n / F ≤
      ((∑ k ∈ Finset.range (n + 1), b k) - ∑ k ∈ Finset.range (m + 1), b k) / F *
        ((n : ℝ) / ((n : ℝ) - m)) := by
  have hdiff : (∑ k ∈ Finset.range (n + 1), b k) - ∑ k ∈ Finset.range (m + 1), b k =
      ∑ k ∈ Finset.Ico (m + 1) (n + 1), b k :=
    (Finset.sum_Ico_eq_sub b (Nat.add_le_add_right hmn.le 1)).symm
  have hbound : ((n - m : ℕ) : ℝ) * b n ≤
      (∑ k ∈ Finset.range (n + 1), b k) - ∑ k ∈ Finset.range (m + 1), b k := by
    rw [hdiff]
    calc
      _ = ∑ _k ∈ Finset.Ico (m + 1) (n + 1), b n := by
        simp [nsmul_eq_mul, show n + 1 - (m + 1) = n - m by omega]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        exact hanti (Nat.le_of_lt_succ (Finset.mem_Ico.1 hk).2)
  rw [Nat.cast_sub hmn.le] at hbound
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
  calc
    (n : ℝ) * b n / F = ((n : ℝ) / ((n : ℝ) - m)) *
        ((((n : ℝ) - m) * b n) / F) := by field_simp
    _ ≤ ((n : ℝ) / ((n : ℝ) - m)) *
        (((∑ k ∈ Finset.range (n + 1), b k) - ∑ k ∈ Finset.range (m + 1), b k) / F) := by
      gcongr
    _ = _ := by ring


private theorem tendsto_monotoneDensityScale {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun c : ℝ => (c ^ ρ - 1) / (c - 1) / Real.Gamma (1 + ρ))
      (𝓝[≠] 1) (𝓝 (1 / Real.Gamma ρ)) := by
  have hd := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := ρ)
    (Or.inl one_ne_zero)).tendsto_slope
  simp only [Real.one_rpow, mul_one] at hd
  have hdG := hd.div_const (Real.Gamma (1 + ρ))
  have hGamma : Real.Gamma (1 + ρ) = ρ * Real.Gamma ρ := by
    rw [add_comm, Real.Gamma_add_one hρ.ne']
  have hL : ρ / Real.Gamma (1 + ρ) = 1 / Real.Gamma ρ := by
    rw [hGamma]
    have hp := Real.Gamma_pos_of_pos hρ
    field_simp
  rw [← hL]
  apply hdG.congr'
  filter_upwards [] with c
  simp only [slope, Real.one_rpow, smul_eq_mul, vsub_eq_sub]
  ring

private theorem tendsto_interval_lower {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ c : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ)
    (hc : 0 < c) (hc1 : 1 < c) :
    Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.range (⌊c * n⌋₊ + 1), a k) - ∑ k ∈ Finset.range (n + 1), a k) /
        (∑' k : ℕ, a k * generatingBase n ^ k) * ((n : ℝ) / (⌊c * n⌋₊ - n))) atTop
      (𝓝 ((c ^ ρ - 1) / (c - 1) / Real.Gamma (1 + ρ))) := by
  have hk : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := c) hc.le).comp
      tendsto_natCast_atTop_atTop
  have hfac := ((hk.sub_const 1).inv₀ (sub_ne_zero.mpr hc1.ne'))
  have hdiff := (tendsto_sum_range_floor_div_generating ha hF hc).sub
    (tendsto_sum_range_div_generating_unnormalized ha hF)
  have hlim : Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.range (⌊c * n⌋₊ + 1), a k) /
          (∑' k : ℕ, a k * generatingBase n ^ k) -
        (∑ k ∈ Finset.range (n + 1), a k) /
          (∑' k : ℕ, a k * generatingBase n ^ k)) *
        (((⌊c * n⌋₊ : ℝ) / n - 1)⁻¹)) atTop
      (𝓝 ((c ^ ρ / Real.Gamma (1 + ρ) - 1 / Real.Gamma (1 + ρ)) * (c - 1)⁻¹)) :=
    hdiff.mul hfac
  rw [show (c ^ ρ / Real.Gamma (1 + ρ) - 1 / Real.Gamma (1 + ρ)) * (c - 1)⁻¹ =
      (c ^ ρ - 1) / (c - 1) / Real.Gamma (1 + ρ) by
    field_simp [sub_ne_zero.mpr hc1.ne']] at hlim
  apply hlim.congr'
  have hmn : ∀ᶠ n : ℕ in atTop, n < ⌊c * n⌋₊ := by
    filter_upwards [hk.eventually (lt_mem_nhds hc1), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlt : (n : ℝ) < ⌊c * n⌋₊ := by
      simpa using (lt_div_iff₀ hn0).1 hn
    exact_mod_cast hlt
  filter_upwards [hmn, eventually_ge_atTop 1] with n hnm hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

private theorem tendsto_interval_upper {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ c : ℝ}
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, a n * generatingBase x ^ n) ρ)
    (hc : 0 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.range (n + 1), a k) - ∑ k ∈ Finset.range (⌊c * n⌋₊ + 1), a k) /
        (∑' k : ℕ, a k * generatingBase n ^ k) *
          ((n : ℝ) / ((n : ℝ) - ⌊c * n⌋₊))) atTop
      (𝓝 ((c ^ ρ - 1) / (c - 1) / Real.Gamma (1 + ρ))) := by
  have hk : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := c) hc.le).comp
      tendsto_natCast_atTop_atTop
  have hfac := ((tendsto_const_nhds.sub hk).inv₀ (sub_ne_zero.mpr hc1.ne'))
  have hdiff := (tendsto_sum_range_div_generating_unnormalized ha hF).sub
    (tendsto_sum_range_floor_div_generating ha hF hc)
  have hlim : Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.range (n + 1), a k) /
          (∑' k : ℕ, a k * generatingBase n ^ k) -
        (∑ k ∈ Finset.range (⌊c * n⌋₊ + 1), a k) /
          (∑' k : ℕ, a k * generatingBase n ^ k)) *
        ((1 - (⌊c * n⌋₊ : ℝ) / n)⁻¹)) atTop
      (𝓝 ((1 / Real.Gamma (1 + ρ) - c ^ ρ / Real.Gamma (1 + ρ)) * (1 - c)⁻¹)) :=
    hdiff.mul hfac
  rw [show (1 / Real.Gamma (1 + ρ) - c ^ ρ / Real.Gamma (1 + ρ)) * (1 - c)⁻¹ =
      (c ^ ρ - 1) / (c - 1) / Real.Gamma (1 + ρ) by
    field_simp [sub_ne_zero.mpr hc1.ne, sub_ne_zero.mpr hc1.ne']; ring] at hlim
  apply hlim.congr'
  have hmn : ∀ᶠ n : ℕ in atTop, ⌊c * n⌋₊ < n := by
    filter_upwards [hk.eventually (gt_mem_nhds hc1), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlt : (⌊c * n⌋₊ : ℝ) < n := by
      simpa using (div_lt_iff₀ hn0).1 hn
    exact_mod_cast hlt
  filter_upwards [hmn, eventually_ge_atTop 1] with n hmn hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- **Monotone-tail Tauberian theorem.** If `b` is nonnegative and antitone and its generating
function `F x = ∑ bₙ (generatingBase x)ⁿ` is regularly varying of index `ρ > 0`, then
`n bₙ ∼ F n / Γ(ρ)`. Antitonicity forces `ρ ≤ 1`, since `F x ≤ b 0 · max 1 x`.
See [BinghamGoldieTeugels1989], Theorem 8.1.6. -/
theorem tendsto_natCast_mul_div_generating_of_antitone {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hanti : Antitone b) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, b n * generatingBase x ^ n) ρ) :
    Tendsto (fun n : ℕ => (n : ℝ) * b n / ∑' k : ℕ, b k * generatingBase n ^ k) atTop
      (𝓝 (1 / Real.Gamma ρ)) := by
  have hq := tendsto_monotoneDensityScale hρ
  rw [tendsto_order]
  constructor
  · intro r hr
    have hqR := hq.mono_left (nhdsGT_le_nhdsNE 1)
    have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), r < (c ^ ρ - 1) / (c - 1) /
        Real.Gamma (1 + ρ) := hqR.eventually (lt_mem_nhds hr)
    have hcgt : ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c := self_mem_nhdsWithin
    obtain ⟨c, hc1, hcr⟩ := (hcgt.and hev).exists
    have hc : 0 < c := zero_lt_one.trans hc1
    have hB := ((tendsto_interval_lower hb hF hc hc1).eventually (lt_mem_nhds hcr))
    have hk : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := c) hc.le).comp
      tendsto_natCast_atTop_atTop
    have hmn : ∀ᶠ n : ℕ in atTop, n < ⌊c * n⌋₊ := by
      filter_upwards [hk.eventually (lt_mem_nhds hc1), eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hlt : (n : ℝ) < ⌊c * n⌋₊ := by simpa using (lt_div_iff₀ hn0).1 hn
      exact_mod_cast hlt
    filter_upwards [hB, hmn, tendsto_natCast_atTop_atTop.eventually
      (eventually_pos_generating hb hF), eventually_ge_atTop 1] with n hBn hmn hFn hn
    exact hBn.trans_le (interval_lower_bound hanti hmn hn hFn)
  · intro r hr
    have hqL := hq.mono_left (nhdsLT_le_nhdsNE 1)
    have hev : ∀ᶠ c in 𝓝[<] (1 : ℝ), (c ^ ρ - 1) / (c - 1) /
        Real.Gamma (1 + ρ) < r := hqL.eventually (gt_mem_nhds hr)
    have hcp : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hclt : ∀ᶠ c in 𝓝[<] (1 : ℝ), c < 1 := self_mem_nhdsWithin
    obtain ⟨c, hc1, hc, hcr⟩ := (hclt.and (hcp.and hev)).exists
    have hB := ((tendsto_interval_upper hb hF hc hc1).eventually (gt_mem_nhds hcr))
    have hk : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := c) hc.le).comp
      tendsto_natCast_atTop_atTop
    have hmn : ∀ᶠ n : ℕ in atTop, ⌊c * n⌋₊ < n := by
      filter_upwards [hk.eventually (gt_mem_nhds hc1), eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hlt : (⌊c * n⌋₊ : ℝ) < n := by simpa using (div_lt_iff₀ hn0).1 hn
      exact_mod_cast hlt
    filter_upwards [hB, hmn, tendsto_natCast_atTop_atTop.eventually
      (eventually_pos_generating hb hF), eventually_ge_atTop 1] with n hBn hmn hFn hn
    exact (interval_upper_bound hanti hmn hn hFn).trans_lt hBn

private theorem tendsto_neg_mul_log_generatingBase :
    Tendsto (fun x : ℝ => -x * Real.log (generatingBase x)) atTop (𝓝 1) := by
  have hd := (Real.hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope_zero_left
  simp only [inv_one, Real.log_one, sub_zero, smul_eq_mul] at hd
  have hmap : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact neg_lt_zero.mpr (inv_pos.mpr hx)
  apply (hd.comp hmap).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp [generatingBase, max_eq_right hx.le, sub_eq_add_neg]

/-- **Abelian theorem for slowly varying coefficients.** If `cₙ ∼ h n` for a measurable,
nonnegative, slowly varying `h`, then `∑ cₙ (generatingBase x)ⁿ ∼ x h x` as `x → ∞`. -/
theorem tendsto_generating_div_mul_of_slowlyVarying {c : ℕ → ℝ} {h : ℝ → ℝ}
    (hmeas : Measurable h) (hnn : ∀ x, 0 < x → 0 ≤ h x) (hh : SlowlyVarying h)
    (hc : Tendsto (fun n : ℕ => c n / h n) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (∑' n : ℕ, c n * generatingBase x ^ n) / (x * h x)) atTop
      (𝓝 1) := by
  let y (x : ℝ) := (-Real.log (generatingBase x))⁻¹
  have hy : Tendsto (fun x => y x / x) atTop (𝓝 1) := by
    have hlim : Tendsto (fun x : ℝ => (-x * Real.log (generatingBase x))⁻¹)
        atTop (𝓝 1) := by
      simpa only [inv_one] using tendsto_neg_mul_log_generatingBase.inv₀ one_ne_zero
    apply hlim.congr'
    exact Eventually.of_forall fun x => by simp [y, div_eq_mul_inv, mul_comm]
  have hyTop : Tendsto y atTop atTop := by
    apply (Filter.Tendsto.pos_mul_atTop one_pos hy tendsto_id).congr'
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    exact div_mul_cancel₀ _ hx
  have hslow := WienerHopfTauberian.tendsto_slow_ratio hmeas hnn hh one_pos hy
  have hlim := ((WienerHopfTauberian.tendsto_exponential_series_div hmeas hnn hh hc).comp
    hyTop).mul hslow
  have hhn : ∀ᶠ x in atTop, h (y x) ≠ 0 := by
    filter_upwards [hslow.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with x hx he
    simp [he] at hx
  apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa only [mul_one] using hlim).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hhn] with x hx hne
  have hs0 : 0 < generatingBase x := by
    rw [generatingBase, max_eq_right hx.le]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have he : Real.exp (-1 / y x) = generatingBase x := by
    rw [show -1 / y x = Real.log (generatingBase x) by simp [y, div_eq_mul_inv],
      Real.exp_log hs0]
  simp only [Function.comp_def, he]
  rw [div_mul_div_cancel₀ hne]
  have hbase : 1 - generatingBase x = x⁻¹ := by simp [generatingBase, max_eq_right hx.le]
  rw [hbase, mul_comm x⁻¹, ← div_eq_mul_inv, div_div]

/-- The exponential of the logarithmic series of `c` at the generating-function base,
`exp (∑_{k ≥ 1} c k (generatingBase x)ᵏ / k)`. The series starts at `k = 1` and never reads
`c 0`. The value is `1` for `x ≤ 1`, and also `1` (`= exp 0`) wherever the series is not
summable (totalized `tsum`). For `c k = P(W_k ≥ 0)` it is the source's `Λ(1 / (1 - s))`,
extended by `1` for `x ≤ 1`. -/
noncomputable def expLogSeries (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (∑' k : ℕ, c (k + 1) / ((k : ℝ) + 1) * generatingBase x ^ (k + 1))

/-- `expLogSeries` is positive. -/
theorem expLogSeries_pos (c : ℕ → ℝ) (x : ℝ) : 0 < expLogSeries c x := by
  exact Real.exp_pos _

/-- `expLogSeries` is one at and below one. -/
theorem expLogSeries_of_le_one (c : ℕ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    expLogSeries c x = 1 := by
  simp [expLogSeries, generatingBase_of_le_one hx]

private theorem summable_expLogSeries_terms {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c (k + 1))
    (hbdd : BddAbove (Set.range c)) (x : ℝ) :
    Summable (fun k : ℕ => c (k + 1) / ((k : ℝ) + 1) * generatingBase x ^ (k + 1)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hcC (k : ℕ) : c (k + 1) ≤ C := hC ⟨k + 1, rfl⟩
  have hC0 : 0 ≤ C := (hc 0).trans (hcC 0)
  have hs0 : 0 ≤ generatingBase x := (generatingBase_mem_Ico x).1
  have hs1 : generatingBase x < 1 := (generatingBase_mem_Ico x).2
  have hgeo : Summable (fun k : ℕ => C * generatingBase x ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hs0 hs1).mul_left C).comp_injective
      (add_left_injective 1)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (div_nonneg (hc k) (by positivity))
    (pow_nonneg hs0 _)) (fun k => ?_) hgeo
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hdiv : c (k + 1) / ((k : ℝ) + 1) ≤ C := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hcC k]
  exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg hs0 _)

/-- If the coefficients `c (k + 1)` are nonnegative and bounded above, `expLogSeries c` is
monotone. -/
theorem monotone_expLogSeries {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c (k + 1))
    (hbdd : BddAbove (Set.range c)) :
    Monotone (expLogSeries c) := by
  intro x y hxy
  apply Real.exp_le_exp.2
  apply Summable.tsum_le_tsum _ (summable_expLogSeries_terms hc hbdd x)
    (summable_expLogSeries_terms hc hbdd y)
  intro k
  have hs0 : 0 ≤ generatingBase x := (generatingBase_mem_Ico x).1
  have hbase : generatingBase x ≤ generatingBase y := generatingBase_mono hxy
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hbase _)
    (div_nonneg (hc k) (by positivity))

/-- **Rogozin's lemma.** If the Cesàro means `(c 1 + ⋯ + c n) / n` tend to zero, then
`expLogSeries c` is slowly varying. The premise is in the form of `Filter.Tendsto.cesaro`
applied to `fun k => c (k + 1)`. See [Rogozin1971], Lemma 1. -/
theorem slowlyVarying_expLogSeries {c : ℕ → ℝ}
    (hc : Tendsto
      (fun n : ℕ => (n⁻¹ : ℝ) * ∑ k ∈ Finset.range n, c (k + 1)) atTop (𝓝 0)) :
    SlowlyVarying (expLogSeries c) := by
  intro a ha
  let g := WienerHopfTauberian.logCoefficientSeries c
  have hinc := WienerHopfTauberian.tendsto_logCoefficientSeries_increment hc (Real.log a)
  have hlog := Real.continuous_exp.continuousAt.tendsto.comp (hinc.comp Real.tendsto_log_atTop)
  have hbase (x : ℝ) (hx : 1 ≤ x) :
      1 - Real.exp (-Real.log x) = generatingBase x := by
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hx), generatingBase, max_eq_right hx]
  apply (show Tendsto (fun x => Real.exp (g (Real.log x + Real.log a) - g (Real.log x)))
    atTop (𝓝 1) by simpa [Function.comp_def] using hlog).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop a⁻¹] with x hx hax
  have ha1 : 1 ≤ a * x := by
    simpa [ha.ne'] using mul_le_mul_of_nonneg_left hax ha.le
  rw [add_comm (Real.log x), ← Real.log_mul ha.ne' (zero_lt_one.trans_le hx).ne', Real.exp_sub]
  simp only [g, WienerHopfTauberian.logCoefficientSeries, hbase x hx,
    hbase (a * x) ha1, expLogSeries]

private theorem weighted_density {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hanti : Antitone a)
    (hF : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, (n : ℝ) * a n * generatingBase x ^ n) 1) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * a n /
      (∑' k : ℕ, (k : ℝ) * a k * generatingBase n ^ k)) atTop (𝓝 1) := by
  let w (n : ℕ) := (n : ℝ) * a n
  let F (x : ℝ) := ∑' k : ℕ, w k * generatingBase x ^ k
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (Nat.cast_nonneg _) (ha _)
  have hpos := tendsto_natCast_atTop_atTop.eventually (eventually_pos_generating hw hF)
  let Q (m n : ℕ) := (∑ k ∈ Finset.range (m + 1), w k) -
    (∑ k ∈ Finset.range (n + 1), w k)
  have hQ (m n : ℕ) (hnm : n ≤ m) :
      Q m n = ∑ k ∈ Finset.Ico (n + 1) (m + 1), w k :=
    (Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hnm)).symm
  have hlow (m n : ℕ) (hnm : n < m) :
      Q m n ≤ ((m : ℝ) - n) * ((m : ℝ) * a n) := by
    rw [hQ _ _ hnm.le, ← Nat.cast_sub hnm.le]
    calc
      _ ≤ ∑ _k ∈ Finset.Ico (n + 1) (m + 1), ((m : ℝ) * a n) := by
        apply Finset.sum_le_sum
        intro k hk
        dsimp [w]
        have h := Finset.mem_Ico.mp hk
        exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ h.2)
          (hanti ((Nat.le_succ n).trans h.1)) (ha k) (Nat.cast_nonneg _)
      _ = _ := by simp [nsmul_eq_mul, show m + 1 - (n + 1) = m - n by omega]
  have hupp (m n : ℕ) (hmn : m < n) :
      ((n : ℝ) - m) * ((m : ℝ) * a n) ≤ Q n m := by
    rw [hQ _ _ hmn.le, ← Nat.cast_sub hmn.le]
    calc
      _ = ∑ _k ∈ Finset.Ico (m + 1) (n + 1), ((m : ℝ) * a n) := by
        simp [nsmul_eq_mul, show n + 1 - (m + 1) = n - m by omega]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        dsimp [w]
        have h := Finset.mem_Ico.mp hk
        exact mul_le_mul (by exact_mod_cast (Nat.le_succ m).trans h.1)
          (hanti (Nat.le_of_lt_succ h.2)) (ha n) (Nat.cast_nonneg _)
  have hg : Real.Gamma (1 + (1 : ℝ)) = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  have hnear : Tendsto (fun c : ℝ => 1 / c) (𝓝 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun c : ℝ => 1 / c) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    simpa using hcont.tendsto
  have hscale (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => (n : ℝ)^2 * a n / F n) atTop (𝓝 1)
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨c, hc, hcR⟩ : ∃ c : ℝ, 1 < c ∧ r < 1 / c := by
      have h' : ∀ᶠ c : ℝ in 𝓝[>] 1, r < 1 / c :=
        nhdsWithin_le_nhds (hnear.eventually (lt_mem_nhds hr))
      exact ((show ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c from self_mem_nhdsWithin).and h').exists
    have hc0 := zero_lt_one.trans hc
    have hlim := (tendsto_interval_lower hw hF hc0 hc).div (hscale c hc0) hc0.ne'
    have hconst : (c ^ (1 : ℝ) - 1) / (c - 1) / Real.Gamma (1 + (1 : ℝ)) = 1 := by
      simp [hg, sub_ne_zero.mpr hc.ne']
    rw [hconst] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hcR),
      (hscale c hc0).eventually (lt_mem_nhds hc), hpos,
      eventually_gt_atTop (0 : ℕ)] with n hn hnm hFn hn0
    let m := ⌊c * (n : ℝ)⌋₊
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnmR : (n : ℝ) < m := by simpa using (lt_div_iff₀ hnR).mp hnm
    have hnmN : n < m := by exact_mod_cast hnmR
    have hmR := hnR.trans hnmR
    have hD := sub_pos.mpr hnmR
    change r < Q m n / F n * ((n : ℝ) / ((m : ℝ) - n)) / ((m : ℝ) / n) at hn
    refine hn.trans_le ?_
    calc
      _ ≤ ((((m : ℝ) - n) * ((m : ℝ) * a n)) / F n) *
          ((n : ℝ) / ((m : ℝ) - n)) / ((m : ℝ) / n) := by gcongr; exact hlow _ _ hnmN
      _ = _ := by field_simp
  · obtain ⟨c, hc, hc0, hcR⟩ : ∃ c : ℝ, c < 1 ∧ 0 < c ∧ 1 / c < r := by
      have h' : ∀ᶠ c : ℝ in 𝓝[<] 1, 1 / c < r :=
        nhdsWithin_le_nhds (hnear.eventually (gt_mem_nhds hr))
      have hp : ∀ᶠ c : ℝ in 𝓝[<] 1, 0 < c :=
        nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
      exact ((show ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 from self_mem_nhdsWithin).and
        (hp.and h')).exists
    have hlim := (tendsto_interval_upper hw hF hc0 hc).div (hscale c hc0) hc0.ne'
    have hconst : (c ^ (1 : ℝ) - 1) / (c - 1) / Real.Gamma (1 + (1 : ℝ)) = 1 := by
      simp [hg, sub_ne_zero.mpr hc.ne]
    rw [hconst] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hcR),
      (hscale c hc0).eventually (gt_mem_nhds hc),
      (hscale c hc0).eventually (lt_mem_nhds hc0), hpos,
      eventually_gt_atTop (0 : ℕ)] with n hn hmn hm0 hFn hn0
    let m := ⌊c * (n : ℝ)⌋₊
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hmnR : (m : ℝ) < n := by simpa using (div_lt_iff₀ hnR).mp hmn
    have hmnN : m < n := by exact_mod_cast hmnR
    have hmR : (0 : ℝ) < m := by simpa using (lt_div_iff₀ hnR).mp hm0
    have hD := sub_pos.mpr hmnR
    change Q n m / F n * ((n : ℝ) / ((n : ℝ) - m)) / ((m : ℝ) / n) < r at hn
    apply lt_of_le_of_lt _ hn
    calc
      _ = ((((n : ℝ) - m) * ((m : ℝ) * a n)) / F n) *
          ((n : ℝ) / ((n : ℝ) - m)) / ((m : ℝ) / n) := by field_simp
      _ ≤ _ := by gcongr; exact hupp _ _ hmnN

/-- **Zero-index monotone density for generating functions of the form
`exp (∑ cₖ sᵏ / k)`.** Let `a` be nonnegative and antitone with
`∑ aₙ sⁿ = exp (∑_{k ≥ 1} c k sᵏ / k)` on `[0, 1)`, and let `cₙ ∼ h n` for a
measurable, nonnegative, slowly varying `h` tending to zero. Then
`n aₙ ∼ h n · expLogSeries c n`.
This is the de Haan step of [KortchemskiRichier2020Condensation], Proposition 3.3, for
`aₙ = P(ζ > n)`. -/
theorem tendsto_natCast_mul_div_expLogSeries_of_antitone {a c : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hanti : Antitone a)
    (hexp : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ∑' n : ℕ, a n * s ^ n =
        Real.exp (∑' k : ℕ, c (k + 1) / ((k : ℝ) + 1) * s ^ (k + 1)))
    {h : ℝ → ℝ} (hmeas : Measurable h) (hnn : ∀ x, 0 < x → 0 ≤ h x)
    (hh : SlowlyVarying h)
    (hh0 : Tendsto h atTop (𝓝 0)) (hc : Tendsto (fun n : ℕ => c n / h n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * a n / (h n * expLogSeries c n)) atTop (𝓝 1) := by
  let L := expLogSeries c
  let w (n : ℕ) := (n : ℝ) * a n
  let F (x : ℝ) := ∑' n : ℕ, w n * generatingBase x ^ n
  let Q (x : ℝ) := x * (h x * L x)
  have hN : ∀ᶠ n : ℕ in atTop, h n ≠ 0 := by
    filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn he
    simp [he] at hn
  have hc0 : Tendsto c atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ => c n / h n * h n) atTop (𝓝 0) by
      simpa using hc.mul (hh0.comp tendsto_natCast_atTop_atTop)).congr'
    filter_upwards [hN] with n hn
    exact div_mul_cancel₀ _ hn
  have hcshift : Tendsto (fun n : ℕ => c (n + 1)) atTop (𝓝 0) :=
    hc0.comp (tendsto_add_atTop_nat 1)
  have hΛ := slowlyVarying_expLogSeries hcshift.cesaro
  have hAbel := tendsto_generating_div_mul_of_slowlyVarying hmeas hnn hh hc
  have hhmul : Tendsto (fun x => x * h x) atTop atTop := by
    simpa using SlowVariation.slow_rpow_mul_tendsto_atTop hmeas hnn hh
      (ε := 1) one_pos
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < h x := by
    filter_upwards [hhmul.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    exact pos_of_mul_pos_right hx hx0.le
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto c hc0).subset_closedBall (0 : ℝ)
  have hCb (n : ℕ) : ‖c n‖ ≤ C := by
    simpa using hC (Set.mem_range_self n)
  have hClinear (n : ℕ) : ‖c (n + 1)‖ ≤ C * ((n : ℝ) + 1) :=
    (hCb _).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hCb 0)) (by simp))
  have hweighted {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
      (∑' n : ℕ, w n * s ^ n) =
        Real.exp (∑' k : ℕ, c (k + 1) / ((k : ℝ) + 1) * s ^ (k + 1)) *
        ((∑' n : ℕ, c n * s ^ n) - c 0) := by
    have habs : |s| < 1 := by simpa [abs_of_pos hs.1] using hs.2
    have haC (n : ℕ) : ‖a n‖ ≤ a 0 := by
      rw [Real.norm_of_nonneg (ha n)]
      exact hanti (Nat.zero_le n)
    have h1 := WienerHopfTauberian.hasDerivAt_coefficients haC habs
    have h2 := (WienerHopfTauberian.hasDerivAt_logCoefficients hClinear habs).exp
    have he : (fun t => ∑' n : ℕ, a n * t ^ n) =ᶠ[𝓝 s]
        (fun t => Real.exp (∑' k : ℕ, c (k + 1) / ((k : ℝ) + 1) * t ^ (k + 1))) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hexp t ⟨ht.1.le, ht.2⟩
    have heq := h1.unique (h2.congr_of_eventuallyEq he)
    have hsw (n : ℕ) : ‖w (n + 1)‖ ≤ a 0 * ((n : ℝ) + 1) := by
      simpa [w, Nat.cast_succ, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
        mul_comm] using mul_le_mul_of_nonneg_right (haC (n + 1))
          (by positivity : 0 ≤ (n : ℝ) + 1)
    have hs' : ‖s‖ < 1 := habs
    rw [WienerHopfTauberian.series_eq_zero_add_shift hsw hs',
      WienerHopfTauberian.series_eq_zero_add_shift hClinear hs']
    simp only [w, Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ]
    rw [heq]
    ring
  have hlim : Tendsto (fun x => F x / Q x) atTop (𝓝 1) := by
    have hz : Tendsto (fun x => c 0 / (x * h x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hhmul
    have ht := hAbel.sub hz
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), hpos] with x hx hhx
    have hs0 : 0 < generatingBase x := by
      rw [generatingBase, max_eq_right hx.le]
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
    simp only [F, Q]
    rw [hweighted ⟨hs0, (generatingBase_mem_Ico x).2⟩, ← sub_div]
    change _ = L x * _ / _
    have hL : L x ≠ 0 := (expLogSeries_pos c x).ne'
    field_simp
  have hQ : KaramataTransforms.RegularlyVarying Q 1 := by
    refine ⟨?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with x hx hhx
      exact mul_pos hx (mul_pos hhx (expLogSeries_pos c x))
    · have hr := ((hh b hb).mul (hΛ b hb)).const_mul b
      apply (show Tendsto _ atTop (𝓝 (b ^ (1 : ℝ))) by simpa using hr).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      change b * (h (b * x) / h x * (L (b * x) / L x)) =
        (b * x) * (h (b * x) * L (b * x)) / (x * (h x * L x))
      rw [mul_div_mul_comm, mul_div_cancel_right₀ _ hx.ne', mul_div_mul_comm]
  have hF := (hQ.of_ratio one_pos hlim).2
  have ht := (weighted_density ha hanti hF).mul (hlim.comp tendsto_natCast_atTop_atTop)
  apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa only [one_mul] using ht).congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_pos_generating (a := w) (fun n => mul_nonneg (Nat.cast_nonneg _) (ha n)) hF),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  change (n : ℝ)^2 * a n / F n * (F n / Q n) = _
  rw [div_mul_div_cancel₀ hn.ne']
  simp only [Q, L, pow_two, mul_assoc, mul_div_mul_left _ _ hnR]

end BGW.Analysis.RegularVariation
