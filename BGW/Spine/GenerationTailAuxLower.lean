/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Survival
import Mathlib.MeasureTheory.Integral.Prod

import BGW.Spine.OffSpineMoments
import BGW.Analysis.RegularVariation.Consequences

/-!
# Auxiliary exact-size lower-tail estimates

Private inverse-norming comparisons for the generation lower-tail argument.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.GenerationTailAuxLower

open BGW BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.Scalar
open BGW.Analysis.RegularVariation

private theorem exists_inverseNorming_ratio_le {μ : PMF ℕ} {α αplus : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hαplus : α < αplus) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 0 < y → y ≤ x →
      (inverseNorming a x : ℝ) ≤
        K * (x / y) ^ αplus * (inverseNorming a y : ℝ) := by
  have hα : 0 < α := zero_lt_one.trans h.alpha_mem.1
  let p : ℝ := 1 / αplus
  have hp : 0 < p := one_div_pos.mpr (hα.trans hαplus)
  have hρ : 0 ≤ 1 / α := (one_div_pos.mpr hα).le
  have hαplus0 : 0 < αplus := hα.trans hαplus
  have hδ : 0 < 1 / α - p := by
    dsimp [p]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hα hαplus)
  obtain ⟨C, hC, hpC⟩ := (regularlyVaryingSeq h).exists_potter_global
    h.monotone h.pos hρ hδ
  let D : ℝ := max C 1
  have hD : 1 ≤ D := le_max_right _ _
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hCD : C ≤ D := le_max_left _ _
  let K : ℝ := 4 * (2 * D) ^ αplus
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun x y hy hyx => ?_⟩
  have hx : 0 < x := hy.trans_le hyx
  let j : ℕ := inverseNorming a y
  have hj : 1 ≤ j := one_le_inverseNorming a y
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have haj : y ≤ a j := le_norming_inverseNorming_of_stableDomain h y
  let r : ℝ := (2 * D * (x / y)) ^ (1 / p)
  have hr : 1 ≤ r := by
    dsimp [r]
    apply Real.one_le_rpow _ (one_div_pos.mpr hp).le
    conv_lhs => rw [← one_mul (1 : ℝ)]
    apply mul_le_mul _ _ (by norm_num) (by positivity)
    · nlinarith
    · rw [le_div_iff₀ hy, one_mul]
      exact hyx
  let q : ℕ := ⌈r⌉₊
  have hq : 1 ≤ q := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hr)
  have hrq : r ≤ (q : ℝ) := Nat.le_ceil r
  have hqr : (q : ℝ) ≤ 2 * r := by
    apply Nat.ceil_le_two_mul
    linarith
  let m : ℕ := 2 * q * j
  have hjm : j ≤ m := by
    dsimp [m]
    nlinarith only [hj, hq]
  have hm : 1 ≤ m := hj.trans hjm
  have hpr : ((m : ℝ) / j) ^ p * a j ≤ C * a m := by
    simpa only [p, sub_sub_cancel] using (hpC j m hj hjm).2
  have hrm : r ≤ (m : ℝ) / j := by
    rw [le_div_iff₀ hjR]
    dsimp [m]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hrq hjR.le]
  have hm_rpow : r ^ p ≤ ((m : ℝ) / j) ^ p :=
    Real.rpow_le_rpow (zero_le_one.trans hr) hrm hp.le
  have hrpow : r ^ p = 2 * D * (x / y) := by
    dsimp [r]
    rw [← Real.rpow_mul (by positivity)]
    simp [hp.ne']
  have hcross : x ≤ a m := by
    have htwo : 2 * D * x = 2 * D * (x / y) * y := by
      field_simp
    have hbig : 2 * D * x ≤ D * a m := by
      calc
        2 * D * x = 2 * D * (x / y) * y := htwo
        _ = r ^ p * y := by rw [hrpow]
        _ ≤ ((m : ℝ) / j) ^ p * a j := by gcongr
        _ ≤ C * a m := hpr
        _ ≤ D * a m := mul_le_mul_of_nonneg_right hCD (h.pos m hm).le
    nlinarith
  have him : inverseNorming a x ≤ m := inverseNorming_le hm hcross
  have hpinv : 1 / p = αplus := by simp [p]
  have hmr : (m : ℝ) ≤ 4 * r * j := by
    dsimp [m]
    push_cast
    nlinarith only [hqr, hjR]
  calc
    (inverseNorming a x : ℝ) ≤ m := by exact_mod_cast him
    _ ≤ 4 * r * j := hmr
    _ = K * (x / y) ^ αplus * j := by
      rw [show r = (2 * D * (x / y)) ^ αplus by rw [← hpinv],
        Real.mul_rpow (by positivity) (by positivity)]
      ring

private theorem inverseNorming_mono {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {x y : ℝ} (hxy : x ≤ y) :
    inverseNorming a x ≤ inverseNorming a y := by
  classical
  let ix := inverseNorming a x
  let iy := inverseNorming a y
  have hx : ∃ k : ℕ, 1 ≤ k ∧ x ≤ a k := exists_le_norming h x
  have hy : ∃ k : ℕ, 1 ≤ k ∧ y ≤ a k := exists_le_norming h y
  have hi : iy < ix → ¬(1 ≤ iy ∧ x ≤ a iy) := by
    intro hlt
    exact Nat.find_min hx (by simpa only [ix, iy, inverseNorming, dite_eq_left hx] using hlt)
  by_contra hle
  have hlt : iy < ix := by omega
  apply hi hlt
  exact ⟨one_le_inverseNorming a y,
    hxy.trans (le_norming_inverseNorming_of_stableDomain h y)⟩

private theorem exists_inverseNorming_norming_scaled {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 1 ≤ n →
      L * n ≤ (inverseNorming a (c * a n) : ℝ) := by
  obtain ⟨K, hK, hratio⟩ := exists_inverseNorming_ratio_le h
    (show α < α + 1 by linarith)
  obtain ⟨d, hd, hlow⟩ := exists_le_inverseNorming_norming h
  let J := K * (1 / c) ^ (α + 1)
  have hJ : 0 < J := by dsimp [J]; positivity
  let D := 1 + J
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨d / D, div_pos hd hD, fun n hn => ?_⟩
  have ha := h.pos n hn
  have hca : c ≤ 1 ∨ 1 < c := le_or_gt c 1
  rcases hca with hc1 | hc1
  · have hr' := hratio (a n) (c * a n) (by positivity)
      (mul_le_of_le_one_left ha.le hc1)
    have hsimp : a n / (c * a n) = 1 / c := by field_simp
    rw [hsimp] at hr'
    have hlow' := hlow n hn
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    calc
      d * n ≤ J * inverseNorming a (c * a n) := hlow'.trans hr'
      _ ≤ D * inverseNorming a (c * a n) := by
        apply mul_le_mul_of_nonneg_right (by dsimp [D]; linarith)
        positivity
      _ = (inverseNorming a (c * a n) : ℝ) * D := by ring
  · have hmono : (inverseNorming a (a n) : ℝ) ≤
        inverseNorming a (c * a n) := by
      exact_mod_cast inverseNorming_mono h
        (le_mul_of_one_le_left ha.le hc1.le)
    have hlow' := hlow n hn
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    calc
      d * n ≤ (inverseNorming a (c * a n) : ℝ) := hlow'.trans hmono
      _ ≤ D * inverseNorming a (c * a n) :=
        le_mul_of_one_le_left (by positivity) hD1
      _ = (inverseNorming a (c * a n) : ℝ) * D := by ring

private theorem exists_offSpine_inverseNorming_uncapped_large {μ : PMF ℕ}
    {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a) {δ : ℝ}
    (hδ : 1 < δ) (hδα : δ < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n g : ℕ) (u : ℝ), 1 ≤ n → 2 ≤ u → u ≤ a n →
      (2 * g : ℝ) * a n = u * n →
      (n : ℝ≥0∞) * (∫⁻ k : ℕ,
        ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ))
        ∂spineBranchingLaw μ h.critical g) ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, c, hC₁, hc, hcap⟩ := exists_offSpine_inverseNorming_bound h hδ hδα
  let c₀ := (2 : ℝ) ^ (δ - 1)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨L, hL, hscaled⟩ := exists_inverseNorming_norming_scaled h hc₀
  refine ⟨C₁ + 1 / L, by positivity, fun n g u hn hu hua hg => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := h.pos n hn
  let X := u ^ (δ - 1) * a n
  let ν := spineBranchingLaw μ h.critical g
  have hu0 : 0 < u := by linarith
  have hc₀X : c₀ * a n ≤ X := by
    dsimp [c₀, X]
    apply mul_le_mul_of_nonneg_right _ ha.le
    exact Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hu (by linarith)
  have htail_point (k : ℕ) :
      (if ¬(k : ℝ) ≤ X then ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ))
        else 0) ≤ ENNReal.ofReal (1 / (L * n)) := by
    by_cases hk : (k : ℝ) ≤ X
    · simp [hk]
    · simp only [hk, not_false_eq_true, ite_true]
      apply ENNReal.ofReal_le_ofReal
      apply one_div_le_one_div_of_le (by positivity)
      have hkX : X ≤ (k : ℝ) := le_of_not_ge hk
      calc
        L * (n : ℝ) ≤ (inverseNorming a (c₀ * a n) : ℝ) := hscaled n hn
        _ ≤ (inverseNorming a X : ℝ) := by
          exact_mod_cast inverseNorming_mono h hc₀X
        _ ≤ (inverseNorming a (k : ℝ) : ℝ) := by
          exact_mod_cast inverseNorming_mono h hkX
  have htail : (∫⁻ k : ℕ, (if ¬(k : ℝ) ≤ X then
      ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ)) else 0) ∂ν) ≤
        ENNReal.ofReal (1 / (L * n)) := by
    calc
      _ ≤ ∫⁻ _k : ℕ, ENNReal.ofReal (1 / (L * n)) ∂ν := lintegral_mono htail_point
      _ = _ := by simp [ν]
  have hsplit : (∫⁻ k : ℕ, ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ)) ∂ν) =
      (∫⁻ k : ℕ, (if (k : ℝ) ≤ X then
        ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ)) else 0) ∂ν) +
      (∫⁻ k : ℕ, (if ¬(k : ℝ) ≤ X then
        ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ)) else 0) ∂ν) := by
    rw [← lintegral_add_left (measurable_of_countable _)]
    apply lintegral_congr
    intro k
    by_cases hk : (k : ℝ) ≤ X <;> simp [hk]
  have hcap' := (hcap n g u hn hu hua hg).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          (Real.rpow_nonneg hu0.le _))) hC₁.le))
  simp only [mul_one] at hcap'
  rw [hsplit, mul_add]
  calc
    _ ≤ ENNReal.ofReal C₁ + (n : ℝ≥0∞) * ENNReal.ofReal (1 / (L * n)) :=
      add_le_add hcap' (mul_le_mul_of_nonneg_left htail bot_le)
    _ = ENNReal.ofReal C₁ + ENNReal.ofReal (1 / L) := by
      congr 1
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ))]
      apply congrArg ENNReal.ofReal
      field_simp
    _ = ENNReal.ofReal (C₁ + 1 / L) := by rw [ENNReal.ofReal_add hC₁.le (by positivity)]

private theorem antitone_spine_lintegral (μ : PMF ℕ) (hc : IsCritical μ)
    {F : ℕ → ℝ≥0∞} (hF : Antitone F) :
    Antitone (fun g => ∫⁻ k, F k ∂spineBranchingLaw μ hc g) := by
  have hm := (isCritical_iff_offspringMean_eq_one μ).mp hc
  let ν := (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
    (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure
  let P (g : ℕ) := Measure.pi (fun _ : Fin g => ν)
  let S (g : ℕ) (x : Fin g → ℕ) := ∑ i, (x i - 1)
  have hmap (g : ℕ) : spineBranchingLaw μ hc g = (P g).map (S g) := rfl
  apply antitone_nat_of_succ_le
  intro g
  simp only [hmap, lintegral_map (measurable_of_countable F) (measurable_of_countable (S _))]
  let i : Fin (g + 1) := 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g + 1) => ℕ) i
  have he : MeasurePreserving e (P (g + 1)) (ν.prod (P g)) :=
    measurePreserving_piFinSuccAbove (fun _ => ν) i
  have hsum (x : Fin (g + 1) → ℕ) : S (g + 1) x = x i - 1 + S g (e x).2 := by
    rw [show S (g + 1) x = ∑ j : Fin (g + 1), (x j - 1) from rfl,
      Fin.sum_univ_succAbove _ i]
    rfl
  calc
    _ ≤ ∫⁻ x : Fin (g + 1) → ℕ, F (S g (e x).2) ∂P (g + 1) :=
      lintegral_mono fun x => hF (by rw [hsum]; omega)
    _ = ∫⁻ z : ℕ × (Fin g → ℕ), F (S g z.2) ∂ν.prod (P g) := by
      exact he.lintegral_comp
        (measurable_of_countable (fun z : ℕ × (Fin g → ℕ) => F (S g z.2)))
    _ = _ := by
      rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
      simp [ν]

private theorem exists_offSpine_inverseNorming_at_height {μ : PMF ℕ}
    {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n g : ℕ, N ≤ n →
      η / 4 * (n : ℝ) / a n ≤ (g : ℝ) →
      (n : ℝ≥0∞) * (∫⁻ k : ℕ,
        ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ))
        ∂spineBranchingLaw μ h.critical g) ≤ ENNReal.ofReal B := by
  let δ := (1 + α) / 2
  have hδ : 1 < δ := by dsimp [δ]; linarith [h.alpha_mem.1]
  have hδα : δ < α := by dsimp [δ]; linarith [h.alpha_mem.1]
  obtain ⟨C, hC, hlarge⟩ := exists_offSpine_inverseNorming_uncapped_large h hδ hδα
  let r := 1 - 1 / α
  have hα : 0 < α := zero_lt_one.trans h.alpha_mem.1
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hα).mpr h.alpha_mem.1)
  let c := (η / 8) ^ (1 / r)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let m := fun n : ℕ => ⌊c * (n : ℝ)⌋₊
  let j := fun n : ℕ => ⌈(m n : ℝ) / a (m n)⌉₊
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hfloor : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 0) :=
    BGW.StableTrees.Survival.tendsto_B_div_n h
  have hratio : Tendsto (fun n : ℕ => ((m n : ℝ) / a (m n)) * (a n / n))
      atTop (𝓝 (η / 8)) := by
    have ht := hfloor.div (regularlyVaryingSeq h c hc)
      (Real.rpow_pos_of_pos hc _).ne'
    have hcpow : c / c ^ (1 / α) = η / 8 := by
      calc
        c / c ^ (1 / α) = c ^ (1 : ℝ) / c ^ (1 / α) := by rw [Real.rpow_one]
        _ = c ^ r := (Real.rpow_sub hc _ _).symm
        _ = η / 8 := ?_
      change ((η / 8) ^ (1 / r)) ^ r = _
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
    rw [hcpow] at ht
    apply ht.congr'
    filter_upwards [hm.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1
    have han := (h.pos n hn1).ne'
    have ham := (h.pos (m n) hn).ne'
    change ((m n : ℝ) / n) / (a (m n) / a n) = _
    field_simp
  have hsmall : ∀ᶠ n in atTop, (((m n : ℝ) / a (m n)) + 1) * (a n / n) < η / 4 := by
    have ht := hratio.add hv
    have he := ht.eventually (gt_mem_nhds (show η / 8 + 0 < η / 4 by linarith))
    filter_upwards [he] with n hn
    rw [add_mul, one_mul]
    exact hn
  have haM : Tendsto (fun n => a (m n)) atTop atTop :=
    (BGW.StableTrees.Survival.tendsto_B_atTop h).comp hm
  have hdM : Tendsto (fun n : ℕ => a (m n) / m n) atTop (𝓝 0) := hv.comp hm
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ 1 ≤ m n ∧ c / 2 ≤ (m n : ℝ) / n ∧
      4 ≤ a (m n) ∧ a (m n) ≤ (m n : ℝ) ∧
      (((m n : ℝ) / a (m n)) + 1) * (a n / n) < η / 4 := by
    filter_upwards [eventually_ge_atTop 1, hm.eventually_ge_atTop 1,
      hfloor.eventually (lt_mem_nhds (half_lt_self hc)),
      haM.eventually_ge_atTop 4, hdM.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hsmall] with n hn hm1 hf haM hdm hs
    have hm0 : (0 : ℝ) < m n := by exact_mod_cast hm1
    exact ⟨hn, hm1, hf.le, haM, (div_le_one hm0).mp hdm.le, hs⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨(2 / c) * C, by positivity, N, ?_⟩
  intro n g hn hg
  obtain ⟨hn1, hm1, hmn, haM, hdm, hs⟩ := hN n hn
  have han := h.pos n hn1
  have ham := h.pos (m n) hm1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm0 : (0 : ℝ) < m n := by exact_mod_cast hm1
  have hjlo : (m n : ℝ) / a (m n) ≤ j n := Nat.le_ceil _
  have hjhi : (j n : ℝ) ≤ (m n : ℝ) / a (m n) + 1 := by
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hjg : j n ≤ g := by
    have hb := (mul_le_mul_of_nonneg_right hjhi (div_nonneg han.le hn0.le)).trans hs.le
    have hbg := mul_le_mul_of_nonneg_right hg (div_nonneg han.le hn0.le)
    have he : η / 4 * (n : ℝ) / a n * (a n / n) = η / 4 := by field_simp
    rw [he] at hbg
    exact_mod_cast le_of_mul_le_mul_right (hb.trans hbg) (div_pos han hn0)
  let u := (2 * j n : ℝ) * a (m n) / m n
  have hu : 2 ≤ u := by
    apply (le_div_iff₀ hm0).mpr
    have hh := (div_le_iff₀ ham).mp hjlo
    linarith
  have hu' : u ≤ a (m n) := by
    have hu4 : u ≤ 4 := by
      have hprod := mul_le_mul_of_nonneg_right hjhi ham.le
      have he : ((m n : ℝ) / a (m n) + 1) * a (m n) = m n + a (m n) := by
        field_simp
      rw [he] at hprod
      apply (div_le_iff₀ hm0).mpr
      linarith
    exact hu4.trans haM
  have hgrid : (2 * j n : ℝ) * a (m n) = u * m n := by dsimp [u]; field_simp
  let F := fun k : ℕ => ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ))
  have hF : Antitone F := by
    intro k l hkl
    apply ENNReal.ofReal_le_ofReal
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.zero_lt_one.trans_le (one_le_inverseNorming a (k : ℝ))
    · exact_mod_cast inverseNorming_mono h (by exact_mod_cast hkl)
  have hbound := hlarge (m n) (j n) u hm1 hu hu' hgrid
  have hnat : (n : ℝ≥0∞) ≤ ENNReal.ofReal (2 / c) * (m n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hh := (le_div_iff₀ hn0).mp hmn
    linarith
  calc
    _ ≤ (ENNReal.ofReal (2 / c) * (m n : ℝ≥0∞)) *
        (∫⁻ k, F k ∂spineBranchingLaw μ h.critical (j n)) :=
      mul_le_mul hnat (antitone_spine_lintegral μ h.critical hF hjg) bot_le bot_le
    _ ≤ ENNReal.ofReal ((2 / c) * C) := by
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / c)]
      exact mul_le_mul_of_nonneg_left hbound bot_le

end BGW.Spine.GenerationTailAuxLower
