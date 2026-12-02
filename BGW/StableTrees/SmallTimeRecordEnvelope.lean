/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LadderJumpEstimate
import BGW.StableTrees.SmallTimeEnvelope
import BGW.StableTrees.StablePositiveJumpsAnalysis

/-!
# Small-time records and running-supremum envelope

For `1 < θ < 2`, this module proves eventual weak and strict split records on dyadic prefixes.
The weak failure estimate is transported from the split-descent corollary in
[CurienKortchemski2014], and amplitude slack gives the strict form. A genuine split record has
positive record increment, so `s = 0` is excluded and the zero path has no positive-amplitude
split record. At the Brownian endpoint `θ = 2`, paths are almost surely continuous, so
split records are almost surely absent.

For the same supplier range `1 < θ < 2` and `0 < κ < 1 / θ`, the running supremum has the
eventual upper envelope `supRunning f t ≤ 2 ^ κ * t ^ κ` at positive sufficiently small times.
The constant is deterministic; only the positive threshold depends on the path. On the zero
path the running supremum is zero and the envelope holds for every positive threshold.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

private theorem laplace_second_upper_aux {θ lam : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Real.exp ((2 * lam) ^ θ) - 2 * Real.exp (lam ^ θ) + 1 ≤
      (16 * Real.exp 4 + 16) * lam ^ θ := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  let A : ℝ := 2 ^ θ
  let u : ℝ := lam ^ θ
  have hA : 2 < A ∧ A < 4 := by
    dsimp [A]
    constructor
    · simpa only [Real.rpow_one] using
        (Real.rpow_lt_rpow_left_iff (x := (2 : ℝ)) (y := 1) (z := θ)
          (by norm_num)).mpr hθ.1
    · have h := (Real.rpow_lt_rpow_left_iff (x := (2 : ℝ)) (y := θ) (z := 2)
          (by norm_num)).mpr hθ.2
      norm_num [Real.rpow_two] at h ⊢
      exact h
  have hu0 : 0 ≤ u := Real.rpow_nonneg hlam.le _
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [← Real.one_rpow θ]
    exact Real.rpow_le_rpow hlam.le hlam1 hθ0.le
  have hpow : (2 * lam) ^ θ = A * u := by
    dsimp [A, u]
    exact Real.mul_rpow (by norm_num) hlam.le
  rw [hpow]
  have hulam : u ≤ lam := by
    dsimp [u]
    nth_rw 2 [← Real.rpow_one lam]
    exact Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)
  by_cases hsmall : lam ≤ 1 / 4
  · have hAu : A * u ≤ 1 := by
      have hAu' : A * u ≤ 4 * (1 / 4) :=
        mul_le_mul hA.2.le (hulam.trans hsmall) hu0 (by norm_num)
      norm_num at hAu' ⊢
      exact hAu'
    have hA0 : 0 ≤ A := by linarith [hA.1]
    have hE := Real.abs_exp_sub_one_sub_id_le (x := A * u) (by
      rw [abs_of_nonneg (mul_nonneg hA0 hu0)]
      exact hAu)
    have hup : Real.exp (A * u) ≤ 1 + A * u + (A * u) ^ 2 := by
      have hpos := le_abs_self (Real.exp (A * u) - 1 - A * u)
      linarith [hpos.trans hE]
    have hlow : 1 + u ≤ Real.exp u := by simpa [add_comm] using Real.add_one_le_exp u
    have huSq : u ^ 2 ≤ u := by nlinarith
    have hASq : A ^ 2 ≤ 16 := by nlinarith
    have hExp4 : 1 ≤ Real.exp 4 := by
      have h := Real.add_one_le_exp 4
      norm_num at h
      linarith
    nlinarith [sq_nonneg (A * u)]
  · have hquarter : 1 / 4 < lam := lt_of_not_ge hsmall
    have hu16 : 1 / 16 < u := by
      have h1 : ((1 / 4 : ℝ) ^ (2 : ℝ)) < (1 / 4 : ℝ) ^ θ :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hθ.2
      have h2 : (1 / 4 : ℝ) ^ θ < u :=
        Real.rpow_lt_rpow (by norm_num) hquarter hθ0
      rw [Real.rpow_two] at h1
      norm_num at h1 ⊢
      dsimp [u]
      linarith
    have hAu4 : A * u ≤ 4 := by nlinarith
    have hexp : Real.exp (A * u) ≤ Real.exp 4 := Real.exp_le_exp.mpr hAu4
    have hExp4 : 0 < Real.exp 4 := Real.exp_pos 4
    have hExpU : 0 < Real.exp u := Real.exp_pos u
    nlinarith

private theorem stableLaw_real_Ioi_le_aux {θ R : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hR : 0 < R) :
    (stableLaw θ : Measure ℝ).real (Set.Ioi R) ≤
      ((16 * Real.exp 4 + 16) * (1 / R) ^ θ) / (1 - Real.exp (-1)) ^ 2 := by
  let s : ℝ := 1 / R
  have hs : 0 < s := by dsimp [s]; positivity
  let C : ℝ := Real.exp (-s * R)
  have hC : C < 1 := by
    dsimp [C]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hR)
  have hd : 0 < (1 - C) ^ 2 := sq_pos_of_pos (by linarith)
  let f : ℝ → ℝ := fun x => (1 - Real.exp (-s * x)) ^ 2 / (1 - C) ^ 2
  have h1 := integrable_exp_neg_mul_stableLaw ⟨hθ.1, hθ.2.le⟩ hs.le
  have h2 := integrable_exp_neg_mul_stableLaw ⟨hθ.1, hθ.2.le⟩
    (lam := 2 * s) (mul_nonneg (by norm_num) hs.le)
  have hf : Integrable f (stableLaw θ : Measure ℝ) := by
    have hsq : Integrable (fun x : ℝ => (1 - Real.exp (-s * x)) ^ 2)
        (stableLaw θ : Measure ℝ) := by
      have h := ((integrable_const (1 : ℝ)).sub (h1.const_mul 2)).add h2
      convert h using 1
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [show -(2 * s) * x = (-s * x) + (-s * x) by ring, Real.exp_add]
      ring
    exact hsq.div_const _
  have hle : ∀ x ∈ {x : ℝ | R < x}, 1 ≤ f x := by
    intro x hx
    dsimp [f]
    rw [le_div_iff₀ hd]
    have hE : Real.exp (-s * x) ≤ C := by
      apply Real.exp_le_exp.mpr
      dsimp at hx
      nlinarith
    nlinarith [sq_nonneg (Real.exp (-s * x) - C)]
  have h := hf.measure_le_integral (Eventually.of_forall fun x => by positivity) hle
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal
    (integral_nonneg_of_ae (Eventually.of_forall fun x => by positivity))] at hr
  change (stableLaw θ : Measure ℝ).real {x : ℝ | R < x} ≤ ∫ x, f x ∂(stableLaw θ) at hr
  dsimp [f] at hr
  rw [integral_div] at hr
  have hsr : s * R = 1 := by dsimp [s]; field_simp
  have hCeq : C = Real.exp (-1) := by
    dsimp [C]
    congr 1
    linarith
  rw [hCeq, integral_one_sub_exp_sq_stableLaw ⟨hθ.1, hθ.2.le⟩ hs.le] at hr
  by_cases hR1 : 1 ≤ R
  · have hs1 : s ≤ 1 := by
      dsimp [s]
      exact (div_le_one hR).mpr hR1
    exact hr.trans (div_le_div_of_nonneg_right
      (laplace_second_upper_aux hθ hs hs1) (sq_nonneg _))
  · have hR' : 1 < 1 / R := (one_lt_div hR).mpr (lt_of_not_ge hR1)
    have hden0 : 0 < (1 - Real.exp (-1)) ^ 2 := by
      have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      positivity
    have hden1 : (1 - Real.exp (-1)) ^ 2 ≤ 1 := by
      have he0 : 0 ≤ 1 - Real.exp (-1) := by
        have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      have he1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
      nlinarith [mul_nonneg he0 (sub_nonneg.mpr he1)]
    have hpow1 : 1 ≤ (1 / R) ^ θ := by
      have h := Real.rpow_le_rpow (x := (1 : ℝ)) (y := 1 / R) (z := θ)
        (by norm_num) hR'.le (by linarith [hθ.1])
      simpa only [Real.one_rpow] using h
    let C₁ : ℝ := (16 * Real.exp 4 + 16) / (1 - Real.exp (-1)) ^ 2
    have hC₁ : 1 ≤ C₁ := by
      dsimp [C₁]
      rw [le_div_iff₀ hden0]
      have hexp : 1 ≤ Real.exp 4 := by
        have h := Real.add_one_le_exp 4
        norm_num at h
        linarith
      nlinarith
    calc
      (stableLaw θ : Measure ℝ).real (Set.Ioi R) ≤ 1 := measureReal_le_one
      _ ≤ C₁ * (1 / R) ^ θ := by
        have h := mul_nonneg (sub_nonneg.mpr hC₁)
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / R) θ)
        nlinarith
      _ = ((16 * Real.exp 4 + 16) * (1 / R) ^ θ) /
          (1 - Real.exp (-1)) ^ 2 := by dsimp [C₁]; ring

private theorem measure_dyadic_eval_gt_le_aux {θ κ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (k : ℕ) :
    (stableLocalLaw θ : Measure DLoc)
        {f | ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) < f.1 ((2⁻¹ : ℝ≥0) ^ k)} ≤
      ENNReal.ofReal ((((16 * Real.exp 4 + 16) / (1 - Real.exp (-1)) ^ 2) *
        ((2⁻¹ : ℝ) ^ (1 - κ * θ)) ^ k)) := by
  let t : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
  let x : ℝ := (t : ℝ)
  let R : ℝ := x ^ (κ - 1 / θ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hx : 0 < x := by dsimp [x]; exact_mod_cast ht
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hR : 0 < R := Real.rpow_pos_of_pos hx _
  have hscale : 0 < x ^ (1 / θ) := Real.rpow_pos_of_pos hx _
  have hpre : (fun y : ℝ => x ^ (1 / θ) * y) ⁻¹' Set.Ioi (x ^ κ) = Set.Ioi R := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [show x ^ (1 / θ) * y = y * x ^ (1 / θ) by ring,
      ← div_lt_iff₀ hscale]
    dsimp [R]
    rw [← Real.rpow_sub hx]
  have hpow : (1 / R) ^ θ = ((2⁻¹ : ℝ) ^ (1 - κ * θ)) ^ k := by
    calc
      (1 / R) ^ θ = x ^ ((1 / θ - κ) * θ) := by
        dsimp [R]
        rw [one_div, ← Real.rpow_neg hx.le, ← Real.rpow_mul hx.le]
        congr 1
        ring
      _ = x ^ (1 - κ * θ) := by
        congr 1
        field_simp [ne_of_gt hθ0]
      _ = ((2⁻¹ : ℝ) ^ (1 - κ * θ)) ^ k := by
        dsimp [x, t]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_comm]
  change (stableLocalLaw θ : Measure DLoc) (DLoc.eval t ⁻¹' Set.Ioi (x ^ κ)) ≤ _
  rw [← Measure.map_apply (DLoc.measurable_eval t) measurableSet_Ioi,
    map_eval_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ ht, stableLawAt,
    ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← hpow]
  change (stableLaw θ : Measure ℝ).real (Set.Ioi R) ≤ _
  convert stableLaw_real_Ioi_le_aux hθ hR using 1; ring

private theorem exp_neg_mul_inv_le_aux {C y : ℝ} (hC : 0 < C) (hy : 0 < y) :
    Real.exp (-(C * y⁻¹)) ≤ y / C := by
  have hz : 0 < C * y⁻¹ := by positivity
  have h1 : C * y⁻¹ ≤ Real.exp (C * y⁻¹) := by
    linarith [Real.add_one_le_exp (C * y⁻¹)]
  rw [Real.exp_neg]
  calc
    (Real.exp (C * y⁻¹))⁻¹ ≤ (C * y⁻¹)⁻¹ := inv_anti₀ hz h1
    _ = y / C := by field_simp

private theorem measure_dyadic_crossing_le_aux {θ κ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (k : ℕ) :
    (stableLocalLaw θ : Measure DLoc)
        {f | runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) <
          -((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ)} ≤
      ENNReal.ofReal (((2⁻¹ : ℝ) ^ (1 / (θ - 1) - θ * κ / (θ - 1))) ^ k /
        passageSmallTimeConstant θ) := by
  set s : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k with hs_def
  set β : ℝ := 1 / (θ - 1) - θ * κ / (θ - 1) with hβ_def
  have hs : (0 : ℝ) < s := by rw [hs_def]; positivity
  have hC := passageSmallTimeConstant_pos hθ
  have hxs : ((s : ℝ) ^ κ) = ((s ^ κ : ℝ≥0) : ℝ) := (NNReal.coe_rpow s κ).symm
  rw [hxs]
  refine (measure_runningInfLoc_lt_le_passageTime_le hθ (s ^ κ) s).trans
    ((measure_passageTime_le_le_optimized hθ (s ^ κ) hs).trans
      (ENNReal.ofReal_le_ofReal ?_))
  have hpow : (((s ^ κ : ℝ≥0) : ℝ)) ^ (θ / (θ - 1)) * (s : ℝ) ^ (-1 / (θ - 1)) =
      ((s : ℝ) ^ β)⁻¹ := by
    rw [NNReal.coe_rpow, ← Real.rpow_mul hs.le, ← Real.rpow_add hs,
      ← Real.rpow_neg hs.le, hβ_def]
    congr 1
    ring
  have hsβ : (s : ℝ) ^ β = ((2⁻¹ : ℝ) ^ β) ^ k := by
    have h2 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    rw [hs_def, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat,
      ← Real.rpow_natCast_mul h2, ← Real.rpow_mul_natCast h2, mul_comm]
  rw [mul_assoc, hpow, ← hsβ]
  exact exp_neg_mul_inv_le_aux hC (Real.rpow_pos_of_pos hs _)

private theorem measurable_fullSup_aux {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun f : D T ℝ => ⨆ u, f u) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  have hm := measurable_iSup_eval (T := T) (J := Set.univ) ordConnected_univ
  convert hm using 1
  funext f
  have hb := (isBounded_range f).bddAbove
  have hb' : BddAbove (Set.range (fun u : (Set.univ : Set (Set.Icc (0 : ℝ) T)) => f u)) :=
    hb.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  apply le_antisymm
  · exact ciSup_le fun u => le_ciSup hb' ⟨u, Set.mem_univ _⟩
  · exact ciSup_le fun u => le_ciSup hb u.1

private theorem iSup_restrict_eq_supRunning_aux (f : DLoc) (t : ℝ≥0) :
    (⨆ u, DLoc.restrict t f u) = supRunning f t := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (t : ℝ)) := ⟨⟨0, le_rfl, t.2⟩⟩
  apply le_antisymm
  · apply ciSup_le
    intro u
    exact eval_le_supRunning f (u := ⟨u, u.2.1⟩) (by exact_mod_cast u.2.2)
  · apply supRunning_le
    intro u
    exact le_ciSup (isBounded_range (DLoc.restrict t f)).bddAbove
      ⟨u, u.1.2, by exact_mod_cast u.2⟩

private theorem measure_supRunning_gt_eq_aux {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ) :
    (stableLocalLaw θ : Measure DLoc) {f | a < supRunning f t} =
      (stableLocalLaw θ : Measure DLoc) {f | a < f.1 t - runningInfLoc f t} := by
  let P : Measure DLoc := stableLocalLaw θ
  let B : Set (D (t : ℝ) ℝ) := {g | a < ⨆ u, g u}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (measurable_fullSup_aux ht.le)
  have hm : Measurable (fun f : DLoc => DLoc.restrict t (reversedAt t f)) :=
    (DLoc.measurable_restrict t).comp
      (measurable_reversedAt_uncurry.comp (measurable_const.prodMk measurable_id))
  change P {f | a < supRunning f t} = P {f | a < f.1 t - runningInfLoc f t}
  calc
    P {f | a < supRunning f t} = P (DLoc.restrict t ⁻¹' B) := by
      congr 1
      ext f
      change (a < supRunning f t) ↔ (a < ⨆ u, DLoc.restrict t f u)
      rw [iSup_restrict_eq_supRunning_aux]
    _ = P.map (DLoc.restrict t) B := (Measure.map_apply (DLoc.measurable_restrict t) hB).symm
    _ = P.map (fun f => DLoc.restrict t (reversedAt t f)) B := by
      rw [map_restrict_reversedAt_stableLocalLaw hθ ht]
    _ = P ((fun f => DLoc.restrict t (reversedAt t f)) ⁻¹' B) :=
      Measure.map_apply hm hB
    _ = P {f | a < f.1 t - runningInfLoc f t} := by
      apply measure_congr
      filter_upwards [ae_leftLim_le_stableLocalLaw hθ] with f hf
      apply propext
      change (a < ⨆ u, DLoc.restrict t (reversedAt t f) u) ↔ _
      rw [iSup_restrict_eq_supRunning_aux]
      have hrev := supRunning_reversedAt_window f (t := t) (s := 0)
        (show (0 : ℝ≥0) ≤ t from zero_le) hf (leftLim_eq_of_isBot isBot_zero)
      simp only [tsub_zero] at hrev
      rw [hrev, futureInf_zero_eq_runningInf]

private theorem ae_eventually_dyadic_supRunning_le_two_mul_aux {θ κ : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hκ : κ < 1 / θ) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      supRunning f ((2⁻¹ : ℝ≥0) ^ k) ≤
        2 * ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) := by
  let β₀ : ℝ := 1 / (θ - 1) - θ * κ / (θ - 1)
  let β₁ : ℝ := 1 - κ * θ
  let q₀ : ℝ := (2⁻¹ : ℝ) ^ β₀
  let q₁ : ℝ := (2⁻¹ : ℝ) ^ β₁
  let C₀ : ℝ := 1 / passageSmallTimeConstant θ
  let C₁ : ℝ := (16 * Real.exp 4 + 16) / (1 - Real.exp (-1)) ^ 2
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hθ1 : 0 < θ - 1 := by linarith [hθ.1]
  have hθκ : κ * θ < 1 := (lt_div_iff₀ hθ0).mp hκ
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; rw [← sub_div]; exact div_pos (by linarith) hθ1
  have hβ₁ : 0 < β₁ := by dsimp [β₁]; linarith
  have hq₀ : 0 ≤ q₀ := Real.rpow_nonneg (by norm_num) _
  have hq₀' : q₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ₀
  have hq₁ : 0 ≤ q₁ := Real.rpow_nonneg (by norm_num) _
  have hq₁' : q₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ₁
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity [passageSmallTimeConstant_pos ⟨hθ.1, hθ.2.le⟩]
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let E (k : ℕ) := {f : DLoc | 2 * ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) <
    supRunning f ((2⁻¹ : ℝ≥0) ^ k)}
  have hle (k : ℕ) : (stableLocalLaw θ : Measure DLoc) (E k) ≤
      ENNReal.ofReal (C₀ * q₀ ^ k + C₁ * q₁ ^ k) := by
    let t : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
    let a : ℝ := (t : ℝ) ^ κ
    have ht : 0 < t := by dsimp [t]; positivity
    have hsub : {f : DLoc | 2 * a < f.1 t - runningInfLoc f t} ⊆
        {f : DLoc | a < f.1 t} ∪ {f : DLoc | runningInfLoc f t < -a} := by
      intro f hf
      by_cases he : a < f.1 t
      · exact Or.inl he
      · have hle : f.1 t ≤ a := le_of_not_gt he
        change 2 * a < f.1 t - runningInfLoc f t at hf
        exact Or.inr (by change runningInfLoc f t < -a; linarith)
    calc
      (stableLocalLaw θ : Measure DLoc) (E k) =
          (stableLocalLaw θ : Measure DLoc) {f | 2 * a < f.1 t - runningInfLoc f t} := by
        dsimp [E, a, t]
        exact measure_supRunning_gt_eq_aux ⟨hθ.1, hθ.2.le⟩ t ht (2 * a)
      _ ≤ (stableLocalLaw θ : Measure DLoc) ({f : DLoc | a < f.1 t} ∪
          {f : DLoc | runningInfLoc f t < -a}) := measure_mono hsub
      _ ≤ (stableLocalLaw θ : Measure DLoc) {f : DLoc | a < f.1 t} +
          (stableLocalLaw θ : Measure DLoc) {f : DLoc | runningInfLoc f t < -a} :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (C₁ * q₁ ^ k) + ENNReal.ofReal (C₀ * q₀ ^ k) := by
        apply add_le_add
        · dsimp [a, t, C₁, q₁, β₁]
          exact measure_dyadic_eval_gt_le_aux hθ k
        · have h : (stableLocalLaw θ : Measure DLoc)
              {f | runningInfLoc f t < -a} ≤
                ENNReal.ofReal (q₀ ^ k / passageSmallTimeConstant θ) := by
            dsimp [a, t, q₀, β₀]
            exact measure_dyadic_crossing_le_aux ⟨hθ.1, hθ.2.le⟩ (κ := κ) k
          refine h.trans (ENNReal.ofReal_le_ofReal ?_)
          simp [C₀, div_eq_mul_inv, mul_comm]
      _ = ENNReal.ofReal (C₀ * q₀ ^ k + C₁ * q₁ ^ k) := by
        rw [ENNReal.ofReal_add (mul_nonneg hC₀ (pow_nonneg hq₀ k))
          (mul_nonneg hC₁ (pow_nonneg hq₁ k))]
        ring
  have hsum : (∑' k, (stableLocalLaw θ : Measure DLoc) (E k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => add_nonneg (mul_nonneg hC₀ (pow_nonneg hq₀ k))
        (mul_nonneg hC₁ (pow_nonneg hq₁ k)))
      (((summable_geometric_of_lt_one hq₀ hq₀').mul_left C₀).add
        ((summable_geometric_of_lt_one hq₁ hq₁').mul_left C₁))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with f hf
  exact hf.mono fun _ hk => not_lt.mp hk

/-- The small-prefix split-record failure has the polynomial bound transported from the
split-descent estimate in [CurienKortchemski2014]. -/
theorem measure_ladderSplit_compl_le {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      (stableLocalLaw θ : Measure DLoc).real
          (ladderTimeSplitEvent ε ((ε : ℝ) ^ (1 / θ + η)))ᶜ ≤
        C * (ε : ℝ) ^ descentSplitExponent θ η := by
  obtain ⟨C, hC, hbound⟩ := measure_descentSplit_compl_le hθ hη
  refine ⟨C, hC, fun ε hε hε₁ => ?_⟩
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have ha : 0 < (ε : ℝ) ^ (1 / θ + η) := Real.rpow_pos_of_pos hε' _
  rw [measureReal_def, ← measure_descentSplit_compl_eq_ladder hθ ε _ ha, ← measureReal_def]
  exact hbound ε hε hε₁

/-- Almost surely, every sufficiently large dyadic prefix contains a genuine weak-threshold
split record at amplitude `ε ^ (1 / θ + η)`, where `ε = 2⁻ᵏ`. -/
theorem ae_eventually_dyadic_ladderSplit {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      f ∈ ladderTimeSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
        (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / θ + η)) := by
  obtain ⟨C, hC, hbound⟩ := measure_ladderSplit_compl_le hθ hη
  let γ := descentSplitExponent θ η
  have hγ : 0 < γ := div_pos (mul_pos hη (sub_pos.mpr hθ.1)) (by norm_num)
  let q : ℝ := (2⁻¹ : ℝ) ^ γ
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  let E (k : ℕ) := (ladderTimeSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
    (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / θ + η)))ᶜ
  have hle (k : ℕ) : (stableLocalLaw θ : Measure DLoc) (E k) ≤
      ENNReal.ofReal (C * q ^ k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    have he : q ^ k = (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ γ) := by
      simp only [q, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_comm γ]
    rw [he]
    exact hbound ((2⁻¹ : ℝ≥0) ^ k) (by positivity)
      (pow_le_one₀ (by positivity) (by norm_num))
  have hsum : (∑' k, (stableLocalLaw θ : Measure DLoc) (E k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC.le (pow_nonneg hq k))
      ((summable_geometric_of_lt_one hq hq').mul_left C)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with f hf
  exact hf.mono fun _ hk => not_not.mp hk

/-- Almost surely, every sufficiently large dyadic prefix contains a genuine strict split
record at amplitude `ε ^ (1 / θ + η)`, where `ε = 2⁻ᵏ`. Both the record increment and its
complement in the signed jump satisfy the strict inequality. -/
theorem ae_eventually_dyadic_strictRecordSplit {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      f ∈ ladderStrictTimeSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
        (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / θ + η)) := by
  filter_upwards [ae_eventually_dyadic_ladderSplit hθ (show 0 < η / 2 by positivity)] with f hf
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  let ε : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
  have hε : 0 < (ε : ℝ) := by dsimp [ε]; positivity
  have hε' : (ε : ℝ) < 1 := by
    simp only [ε, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hm : (ε : ℝ) ^ (1 / θ + η) < (ε : ℝ) ^ (1 / θ + η / 2) :=
    Real.rpow_lt_rpow_of_exponent_gt hε hε' (by linarith)
  obtain ⟨s, hs, hpos, hleft, hright⟩ := hk
  exact ⟨s, hs, hpos, hm.trans_le hleft, hm.trans_le hright⟩

/-- Almost surely, the running supremum has eventual upper envelope `2 ^ κ * t ^ κ` whenever
`0 < κ < 1 / θ`. The constant is deterministic; only the positive threshold depends on the
path. -/
theorem ae_smallTime_supRunning_le_rpow {θ κ : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hκ : 0 < κ ∧ κ < 1 / θ) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ ε →
        supRunning f t ≤ (2 : ℝ) ^ κ * (t : ℝ) ^ κ := by
  let κ' : ℝ := (κ + 1 / θ) / 2
  have hκ' : 0 < κ' ∧ κ' < 1 / θ := by
    dsimp [κ']
    constructor <;> linarith [hκ.1, hκ.2]
  have hκκ' : κ < κ' := by dsimp [κ']; linarith [hκ.2]
  let q : ℝ := (2⁻¹ : ℝ) ^ (κ' - κ)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hκκ')
  have htend : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have hsmall : ∀ᶠ k : ℕ in atTop, 2 * q ^ k ≤ 1 := by
    filter_upwards [htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    linarith
  filter_upwards [ae_eventually_dyadic_supRunning_le_two_mul_aux hθ hκ'.2] with f hf
  have hf' : ∀ᶠ k : ℕ in atTop, supRunning f ((2⁻¹ : ℝ≥0) ^ k) ≤
      ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) := by
    filter_upwards [hf, hsmall] with k hk hkq
    have he : ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ') =
        q ^ k * ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) := by
      have hqk : q ^ k = (2⁻¹ : ℝ) ^ ((κ' - κ) * (k : ℝ)) := by
        dsimp [q]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      rw [hqk]
      simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹)]
      congr 1
      ring
    rw [he] at hk
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤
      ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ))) κ]
  obtain ⟨K, hK⟩ := eventually_atTop.mp hf'
  refine ⟨(2⁻¹ : ℝ≥0) ^ K, pow_pos (by norm_num) K, fun t ht htε => ?_⟩
  have hex : ∃ n : ℕ, (2⁻¹ : ℝ≥0) ^ n < t :=
    NNReal.exists_pow_lt_of_lt_one ht (by norm_num)
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, (2⁻¹ : ℝ≥0) ^ n < t ∧
      ∀ m < n, ¬ (2⁻¹ : ℝ≥0) ^ m < t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd (hn.trans_le htε)
      (not_lt.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hkt : t ≤ (2⁻¹ : ℝ≥0) ^ k := not_lt.mp (hmin k (Nat.lt_succ_self k))
  have hKk : K ≤ k := by
    by_contra h
    have hle : (2⁻¹ : ℝ≥0) ^ K ≤ (2⁻¹ : ℝ≥0) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact absurd (hn.trans_le htε) (not_lt.mpr hle)
  calc
    supRunning f t ≤ supRunning f ((2⁻¹ : ℝ≥0) ^ k) := monotone_supRunning f hkt
    _ ≤ (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ κ) := hK k hKk
    _ = (2 : ℝ) ^ κ * (((((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ)) ^ κ) := by
      rw [show (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) =
        2 * (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) by push_cast; ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ κ * (t : ℝ) ^ κ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) κ)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn.le) hκ.1.le

end BGW.StableTrees
