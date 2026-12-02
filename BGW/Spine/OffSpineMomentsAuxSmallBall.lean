/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Scalar.HeightTailCutting
import all BGW.Spine.OffSpineMomentsAuxNormalizer
import BGW.Analysis.RegularVariation.Consequences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Concentration scales for the off-spine generation

Potter comparisons control the Chernoff parameter and the Laplace defect.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.OffSpineAux

open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.Scalar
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


private theorem tendsto_norming_rpow_div {μ : PMF ℕ} {α δ : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hδ : 0 < δ) (hδα : δ < α) :
    Tendsto (fun n : ℕ => (a n) ^ δ / (n : ℝ)) atTop (𝓝 0) := by
  have hα : 0 < α := zero_lt_one.trans h.alpha_mem.1
  let ε : ℝ := (1 / δ - 1 / α) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    exact half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hδ hδα))
  let θ : ℝ := δ * (1 / α + ε) - 1
  have hθ : θ < 0 := by
    dsimp [θ, ε]
    have hδα' : δ * (1 / α) < 1 := by
      rw [mul_one_div]
      apply (div_lt_iff₀ hα).2
      simpa using hδα
    field_simp [hδ.ne', hα.ne']
    nlinarith
  apply tendsto_zero_of_le_mul_rpow le_rfl (C := 1) (γ := θ) hθ
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.rpow_nonneg (h.pos n hn).le _) (by positivity)
  filter_upwards [(regularlyVaryingSeq h).eventually_rpow_le_le
    h.monotone h.pos (one_div_pos.mpr hα).le hε, eventually_ge_atTop 1] with n hp hn1
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [one_mul]
  calc
    (a n) ^ δ / (n : ℝ) ≤ ((n : ℝ) ^ (1 / α + ε)) ^ δ / (n : ℝ) :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (h.pos n hn1).le hp.2 hδ.le) hn.le
    _ = (n : ℝ) ^ θ := by
      rw [← Real.rpow_mul hn.le, Real.rpow_sub hn, Real.rpow_one]
      rw [mul_comm (1 / α + ε) δ]


private theorem exists_lambda_sq_upper {μ : PMF ℕ} {α δ b c : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hb : α < b) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (u t : ℝ), 1 ≤ n → 2 ≤ u →
      c * u * n / a n ≤ u ^ (δ - 1) * a n →
      1 ≤ t →
      t ≤ (inverseNorming a (u ^ (δ - 1) * a n) : ℝ) /
        (inverseNorming a (c * u * n / a n) : ℝ) →
      (u * t ^ (1 / (2 * b)) / a n) ^ 2 ≤ L * ((u ^ δ) / (n : ℝ)) := by
  obtain ⟨K, hK, hrat⟩ := exists_inverseNorming_ratio_le h hb
  have hb0 : 0 < b := by linarith [h.alpha_mem.1]
  refine ⟨K ^ (1 / b) / c, by positivity, ?_⟩
  intro n u t hn hu hwindow ht htI
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := h.pos n hn
  have hu0 : 0 < u := by linarith
  let x := u ^ (δ - 1) * a n
  let y := c * u * n / a n
  have hy : 0 < y := by dsimp [y]; positivity
  have hj : 0 < (inverseNorming a y : ℝ) := by
    exact_mod_cast one_le_inverseNorming a y
  have htK : t ≤ K * (x / y) ^ b :=
    le_of_mul_le_mul_right (((le_div_iff₀ hj).mp htI).trans (hrat x y hy hwindow)) hj
  have hxy : 0 ≤ x / y := div_nonneg (hy.le.trans hwindow) hy.le
  have hp := Real.rpow_le_rpow (zero_le_one.trans ht) htK (by positivity : 0 ≤ 1 / b)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hxy _), ← Real.rpow_mul hxy,
    mul_one_div_cancel hb0.ne', Real.rpow_one] at hp
  have ht2 : (t ^ (1 / (2 * b))) ^ 2 = t ^ (1 / b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans ht)]
    congr 1
    push_cast
    ring
  calc
    (u * t ^ (1 / (2 * b)) / a n) ^ 2 = (u ^ 2 / (a n) ^ 2) * t ^ (1 / b) := by
      rw [div_pow, mul_pow, ht2]
      ring
    _ ≤ (u ^ 2 / (a n) ^ 2) * (K ^ (1 / b) * (x / y)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      dsimp [x, y]
      rw [Real.rpow_sub hu0, Real.rpow_one]
      field_simp


private theorem smallBall_scaled_moment {n g : ℕ} {A u t β p c d r s : ℝ}
    (ha : 0 < A) (hn : (0 : ℝ) < n) (hu : 0 < u) (ht : 0 < t)
    (hg : (2 * g : ℝ) * A = u * n)
    (hr : r = u * t ^ β) (hs : s = r / A) :
    (g : ℝ) * c * s * (d * r ^ (p - 2) * (A ^ 2 / n)) =
      c * d / 2 * (u ^ p * t ^ (β * (p - 1))) := by
  subst r
  subst s
  have gr : (g : ℝ) = u * n / (2 * A) :=
    (eq_div_iff (by positivity)).2 (by linear_combination hg)
  have up : u ^ p = u ^ (p - 2) * (u * u) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_add hu]
    norm_num
  have tp : t ^ (β * (p - 1)) = t ^ (β * (p - 2)) * t ^ β := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [gr, Real.mul_rpow hu.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le, up, tp]
  field_simp

private theorem smallBall_scaled_window {A u t β b δ C : ℝ}
    (ha : 0 < A) (hu : 0 < u) (ht : 1 ≤ t) (hβ : β ≤ b) (hC : 0 ≤ C) :
    (u * t ^ β / A) * (C * u ^ (δ - 1) * A / t ^ b) ≤ C * u ^ δ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [Real.rpow_sub hu, Real.rpow_one]
  have hle : t ^ β / t ^ b ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos ht0 _)).2 (Real.rpow_le_rpow_of_exponent_le ht hβ)
  calc
    u * t ^ β / A * (C * (u ^ δ / u) * A / t ^ b) =
        (C * u ^ δ) * (t ^ β / t ^ b) := by field_simp
    _ ≤ C * u ^ δ := mul_le_of_le_one_right (by positivity) hle

private theorem exists_smallBall_exponent_padding {p δ d C : ℝ}
    (hp : δ < p) (hδ : 0 < δ) (hd : 0 < d) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 2 ≤ u →
      C * u ^ δ ≤ B + (d / 2) * u ^ p := by
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (C / (d / 2)))
  let V := max 2 U
  refine ⟨C * V ^ δ, mul_pos hC (Real.rpow_pos_of_pos
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) _), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  by_cases hUV : V ≤ u
  · have hf := (div_le_iff₀ (half_pos hd)).1 (hU u ((le_max_right _ _).trans hUV))
    rw [Real.rpow_sub hu0] at hf
    have hh := mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hu0.le δ)
    have heq : u ^ p / u ^ δ * (d / 2) * u ^ δ = d / 2 * u ^ p := by
      field_simp
    rw [heq] at hh
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  · have hh := Real.rpow_le_rpow hu0.le (le_of_not_ge hUV) hδ.le
    exact (mul_le_mul_of_nonneg_left hh hC.le).trans (le_add_of_nonneg_right (by positivity))

private theorem smallBall_moment_lower {α p : ℝ} {K : ℝ → ℝ} {D B : ℝ}
    (hpotter : ∀ x r : ℝ, B ≤ x → 1 ≤ r →
      D * r ^ (-(α - p)) * (x ^ (2 - α) / (x * r) ^ (2 - α)) * K (x * r) ≤ K x)
    {A s r : ℝ} (hs : 0 < s) (hr : 1 ≤ r) (hx : B ≤ 1 / s) (hA : 1 / s * r = A) :
    D * r ^ (p - 2) * K A ≤ K (1 / s) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs0 : 0 < 1 / s := one_div_pos.mpr hs
  have hP := hpotter (1 / s) r hx hr
  have hq : (1 / s) ^ (2 - α) / (1 / s * r) ^ (2 - α) = r ^ (-(2 - α)) := by
    rw [Real.mul_rpow hs0.le hr0.le, Real.rpow_neg hr0.le]
    field_simp [Real.rpow_pos_of_pos hs0, Real.rpow_pos_of_pos hr0]
  rw [hq, hA, mul_assoc D, ← Real.rpow_add hr0,
    show -(α - p) + -(2 - α) = p - 2 by ring] at hP
  exact hP

private theorem smallBall_finite_padding {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ γ d : ℝ} (hδ : 1 < δ) (hγ : 0 < γ) (hd : 0 < d)
    (N : ℕ) {n : ℕ} {u t c : ℝ} (hn : 1 ≤ n) (hnN : n ≤ N) (hu : 2 ≤ u) (hua : u ≤ a n)
    (ht : 1 ≤ t)
    (htI : t ≤ (inverseNorming a (u ^ (δ - 1) * a n) : ℝ) /
      (inverseNorming a (c * u * n / a n) : ℝ)) :
    1 ≤ Real.exp (d * ((max 1 (a N)) ^ δ *
        (inverseNorming a ((max 1 (a N)) ^ (δ - 1) * max 1 (a N)) : ℝ) ^ γ)) *
      Real.exp (-d * u ^ δ * t ^ γ) := by
  let A := max 1 (a N)
  have huA : u ≤ A := hua.trans ((h.monotone hnN).trans (le_max_right _ _))
  have haA : a n ≤ A := (h.monotone hnN).trans (le_max_right _ _)
  have hX : u ^ (δ - 1) * a n ≤ A ^ (δ - 1) * A :=
    mul_le_mul (Real.rpow_le_rpow (by linarith) huA (by linarith)) haA
      (h.pos n hn).le (Real.rpow_nonneg (by linarith) _)
  let I := inverseNorming a (A ^ (δ - 1) * A)
  have hcross : u ^ (δ - 1) * a n ≤ a I :=
    hX.trans (le_norming_inverseNorming_of_stableDomain h _)
  have hI : inverseNorming a (u ^ (δ - 1) * a n) ≤ I :=
    inverseNorming_le (one_le_inverseNorming a _) hcross
  have ht' : t ≤ (I : ℝ) :=
    htI.trans ((div_le_self (by positivity) (by exact_mod_cast one_le_inverseNorming a _)).trans
      (by exact_mod_cast hI))
  have hpow : u ^ δ * t ^ γ ≤ A ^ δ * (I : ℝ) ^ γ := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow (by linarith) huA (by linarith)
    · exact Real.rpow_le_rpow (by linarith) ht' hγ.le
    · exact Real.rpow_nonneg (zero_le_one.trans ht) _
    · exact Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  change 1 ≤ Real.exp (d * (A ^ δ * (I : ℝ) ^ γ)) * Real.exp (-d * u ^ δ * t ^ γ)
  conv_lhs => rw [← Real.exp_zero]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hpow hd.le])


private theorem exists_smallBall_scale_cutoff {μ : PMF ℕ} {α δ b c η : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hδ : 0 < δ) (hδα : δ < α) (hb : α < b)
    (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ u t : ℝ, 1 ≤ n → 2 ≤ u → u ≤ a n →
      c * u * n / a n ≤ u ^ (δ - 1) * a n →
      1 ≤ t →
      t ≤ (inverseNorming a (u ^ (δ - 1) * a n) : ℝ) /
        (inverseNorming a (c * u * n / a n) : ℝ) →
      u * t ^ (1 / (2 * b)) / a n < η := by
  obtain ⟨L, hL, hsq⟩ := exists_lambda_sq_upper (δ := δ) h hb hc
  have hlim := (tendsto_norming_rpow_div h hδ hδα).const_mul L
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (Iio_mem_nhds (sq_pos_of_pos hη))] with n hn
  intro u t hn1 hu hua hw ht htI
  have hpow : u ^ δ ≤ (a n) ^ δ := Real.rpow_le_rpow (by linarith) hua hδ.le
  have hlt := (hsq n u t hn1 hu hw ht htI).trans_lt
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _))
      hL.le).trans_lt hn)
  nlinarith only [hlt, hη]

private theorem smallBall_large_n {a : ℕ → ℝ} {n g : ℕ} {α p δ b C c D m B η E : ℝ}
    {K : ℝ → ℝ} {P : ℕ → ℝ → ℝ} {u t : ℝ}
    (ha : 0 < a n) (hn : (0 : ℝ) < n) (hu : 2 ≤ u) (ht : 1 ≤ t) (hb : 0 < b)
    (hg : (2 * g : ℝ) * a n = u * n) (hC : 0 < C) (hc : 0 < c) (hD : 0 < D)
    (hm : 0 < m) (hδp : δ ≤ p) (hp : 1 < p)
    (hη : η ≤ 1 / max B 1)
    (hscale : u * t ^ (1 / (2 * b)) / a n < η)
    (hpotter : ∀ x r : ℝ, B ≤ x → 1 ≤ r →
      D * r ^ (-(α - p)) * (x ^ (2 - α) / (x * r) ^ (2 - α)) * K (x * r) ≤ K x)
    (hmoment : m * (a n) ^ 2 / n ≤ K (a n))
    (hchern : ∀ s z : ℝ, 0 < s → s < η →
      P g z ≤ Real.exp (s * z - (g : ℝ) * c * s * K (1 / s)))
    (hpad : C * u ^ δ ≤ E + (c * (D * m) / 2 / 2) * u ^ p) :
    P g (C * u ^ (δ - 1) * a n / t ^ (1 / b)) ≤
      Real.exp E * Real.exp (-(c * (D * m) / 2 / 2) * u ^ δ *
        t ^ ((1 / (2 * b)) * (p - 1))) := by
  let β : ℝ := 1 / (2 * b)
  let r := u * t ^ β
  let s := r / a n
  let γ := β * (p - 1)
  let d := c * (D * m) / 2
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hu0 : 0 < u := by linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hγ : 0 < γ := mul_pos hβ (sub_pos.mpr hp)
  have htp : 1 ≤ t ^ β := Real.one_le_rpow ht hβ.le
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (by linarith) htp
  have hs : 0 < s := div_pos (zero_lt_one.trans_le hr) ha
  have hsB : B ≤ 1 / s := by
    have hb0 : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hh : s < 1 / max B 1 := hscale.trans_le hη
    exact (le_max_left _ _).trans (le_of_lt ((lt_div_iff₀ hs).2
      (by simpa [mul_comm] using (lt_div_iff₀ hb0).1 hh)))
  have hA : 1 / s * r = a n := by
    dsimp [s]
    field_simp [ne_of_gt (zero_lt_one.trans_le hr)]
  have hKM : (D * m) * r ^ (p - 2) * ((a n) ^ 2 / n) ≤ K (1 / s) := by
    calc
      (D * m) * r ^ (p - 2) * ((a n) ^ 2 / n) =
          (D * r ^ (p - 2)) * (m * (a n) ^ 2 / n) := by ring
      _ ≤ (D * r ^ (p - 2)) * K (a n) :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ ≤ K (1 / s) := smallBall_moment_lower hpotter hs hr hsB hA
  have hdef : d * (u ^ p * t ^ γ) ≤ (g : ℝ) * c * s * K (1 / s) := by
    rw [← smallBall_scaled_moment ha hn hu0 ht0 hg (r := r) (s := s) (d := D * m)
      (c := c) rfl rfl]
    exact mul_le_mul_of_nonneg_left hKM (by positivity)
  have hβb : β ≤ 1 / b := by
    dsimp [β]
    apply one_div_le_one_div_of_le hb
    linarith
  have hcost := smallBall_scaled_window ha hu0 ht hβb hC.le (δ := δ) (C := C)
  have hGt : 1 ≤ t ^ γ := Real.one_le_rpow ht hγ.le
  have hup := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ u by linarith) hδp
  have hd : 0 < d := by dsimp [d]; positivity
  have hsum : d / 2 * u ^ p + d / 2 * u ^ δ * t ^ γ ≤ d * (u ^ p * t ^ γ) := by
    have h1 := mul_le_mul_of_nonneg_left hGt (show 0 ≤ d / 2 * u ^ p by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hup (show 0 ≤ d / 2 by positivity))
      (Real.rpow_nonneg ht0.le γ)
    linarith only [h1, h2]
  change P g (C * u ^ (δ - 1) * a n / t ^ (1 / b)) ≤
    Real.exp E * Real.exp (-(d / 2) * u ^ δ * t ^ γ)
  rw [← Real.exp_add]
  refine (hchern s _ hs hscale).trans (Real.exp_le_exp.mpr ?_)
  change s * (C * u ^ (δ - 1) * a n / t ^ (1 / b)) ≤ C * u ^ δ at hcost
  change C * u ^ δ ≤ E + d / 2 * u ^ p at hpad
  linarith only [hcost, hpad, hdef, hsum]

private theorem exists_smallBall_bound {μ : PMF ℕ} {α δ b c₀ C₀ c η₀ : ℝ}
    {a : ℕ → ℝ} {P : ℕ → ℝ → ℝ}
    (h : StableDomain μ α a) (hδ : 1 < δ) (hδα : δ < α) (hb : α < b)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hc : 0 < c) (hη₀ : 0 < η₀)
    (hprob : ∀ g z, P g z ≤ 1)
    (hchern : ∀ (g : ℕ) (s z : ℝ), 0 < s → s < η₀ →
      P g z ≤ Real.exp (s * z - (g : ℝ) * c * s * truncSecondMoment (stepLaw μ) (1 / s))) :
    ∃ γ C₁ C₂ : ℝ, 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n g : ℕ) (u t : ℝ), 1 ≤ n → 2 ≤ u → u ≤ a n →
        (2 * g : ℝ) * a n = u * n →
        c₀ * u * n / a n ≤ u ^ (δ - 1) * a n →
        1 ≤ t →
        t ≤ (inverseNorming a (u ^ (δ - 1) * a n) : ℝ) /
          (inverseNorming a (c₀ * u * n / a n) : ℝ) →
        P g (C₀ * u ^ (δ - 1) * a n / t ^ (1 / b)) ≤ C₁ * Real.exp (-C₂ * u ^ δ * t ^ γ) := by
  let p := (δ + α) / 2
  have hdp : δ < p := by dsimp [p]; linarith
  have hpa : p < α := by dsimp [p]; linarith
  obtain ⟨D, B, hD, hP⟩ := exists_moment_potter_upper_direct h (sub_pos.mpr hpa)
  obtain ⟨m, _, hm, _, hM⟩ := exists_normalizer_moment_bounds h
  let η := min η₀ (1 / max B 1)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hb0 : 0 < b := by linarith
  let γ := (1 / (2 * b)) * (p - 1)
  have hγ : 0 < γ := by
    apply mul_pos (by positivity) (by linarith)
  let d := c * (D * m) / 2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨E, _, hE⟩ := exists_smallBall_exponent_padding hdp (by linarith) hd hC₀
  have hevent := (exists_smallBall_scale_cutoff h (by linarith) hδα hb hc₀ hη).and hM
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  let A := max 1 (a N)
  let I := inverseNorming a (A ^ (δ - 1) * A)
  let F := Real.exp ((d / 2) * (A ^ δ * (I : ℝ) ^ γ))
  refine ⟨γ, Real.exp E + F, d / 2, hγ, by dsimp [F]; positivity, half_pos hd, ?_⟩
  intro n g u t hn hu hua hg hw ht htI
  have hF : 0 ≤ F := (Real.exp_pos _).le
  by_cases hNn : N ≤ n
  · have ⟨hscale, hmoment, _⟩ := hN n hNn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hh := smallBall_large_n (h.pos n hn) hn0 hu ht hb0 hg hC₀ hc hD hm hdp.le
      (hδ.trans hdp) (min_le_right _ _) (hscale u t hn hu hua hw ht htI) hP hmoment
      (fun s z hs hsmall => hchern g s z hs (hsmall.trans_le (min_le_left _ _))) (hE u hu)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF) (by positivity))
  · have hh := smallBall_finite_padding h hδ hγ (half_pos hd) N hn (by omega) hu hua ht htI
    exact (hprob _ _).trans (hh.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.exp_pos E).le) (by positivity)))


private theorem inverseNorming_mono {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) : Monotone (inverseNorming a) := by
  intro x y hxy
  exact inverseNorming_le (one_le_inverseNorming a y)
    (hxy.trans (le_norming_inverseNorming_of_stableDomain h y))

private theorem inverseNorming_threshold {x y b K t : ℝ} (hy : 0 < y) (hx : y ≤ x)
    (hb : 0 < b) (hK : 0 < K) (ht : 0 < t) (hpot : t ≤ K * (x / y) ^ b) :
    y ≤ K ^ (1 / b) * x / t ^ (1 / b) := by
  have hxy : 0 ≤ x / y := div_nonneg (hy.le.trans hx) hy.le
  have hp := Real.rpow_le_rpow ht.le hpot (one_div_pos.mpr hb).le
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hxy _), ← Real.rpow_mul hxy,
    mul_one_div_cancel hb.ne', Real.rpow_one] at hp
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).2
  calc
    y * t ^ (1 / b) ≤ y * (K ^ (1 / b) * (x / y)) := mul_le_mul_of_nonneg_left hp hy.le
    _ = K ^ (1 / b) * x := by field_simp

private theorem exists_pow_two_interval {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, (2 : ℝ) ^ j ≤ x ∧ x < (2 : ℝ) ^ (j + 1) := by
  have hex := pow_unbounded_of_one_lt x (show (1 : ℝ) < 2 by norm_num)
  let j := Nat.find hex
  have hj0 : 0 < j := by
    have hj := Nat.find_spec hex
    change x < (2 : ℝ) ^ j at hj
    by_contra! hj0
    simp [Nat.eq_zero_of_le_zero hj0] at hj
    linarith
  refine ⟨j - 1, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  exact Nat.find_spec hex

private theorem dyadic_lintegral_bound (ν : Measure ℕ) {S : Set ℕ}
    (r : ℕ → ℝ) {A : ℝ}
    (hr : ∀ k ∈ S, 1 ≤ r k) (hA : 0 ≤ A)
    (hprob : ∀ j : ℕ,
      ν {k | k ∈ S ∧ (2 : ℝ) ^ j ≤ r k} ≤ ENNReal.ofReal (A * (1 / 4 : ℝ) ^ j)) :
    (∫⁻ k, S.indicator (fun k => ENNReal.ofReal (r k)) k ∂ν) ≤ ENNReal.ofReal (4 * A) := by
  classical
  let E (j : ℕ) := {k | k ∈ S ∧ (2 : ℝ) ^ j ≤ r k}
  let f (j : ℕ) : ℕ → ℝ≥0∞ :=
    (E j).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1)))
  have hpoint : ∀ k, S.indicator (fun k => ENNReal.ofReal (r k)) k ≤ ∑' j, f j k := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨j, hj, hj'⟩ := exists_pow_two_interval (hr k hk)
      have hE : k ∈ E j := ⟨hk, hj⟩
      rw [Set.indicator_of_mem hk]
      have hh : ENNReal.ofReal (r k) ≤ f j k := by
        simpa only [f, Set.indicator_of_mem hE] using ENNReal.ofReal_le_ofReal hj'.le
      exact hh.trans (ENNReal.le_tsum (f := fun j => f j k) j)
    · simp [Set.indicator_of_notMem hk]
  have hsum : Summable (fun j : ℕ => (2 * A) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    _ ≤ ∫⁻ k, ∑' j, f j k ∂ν := lintegral_mono hpoint
    _ = ∑' j, ∫⁻ k, f j k ∂ν :=
      lintegral_tsum (fun j => (measurable_of_countable (f j)).aemeasurable)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 * A) * (1 / 2 : ℝ) ^ j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hi : (∫⁻ k, f j k ∂ν) = ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) * ν (E j) := by
        rw [show f j = (E j).indicator _ by rfl, lintegral_indicator MeasurableSet.of_discrete,
          lintegral_const, Measure.restrict_apply_univ]
      rw [hi]
      have hh := mul_le_mul_right (hprob j) (ENNReal.ofReal ((2 : ℝ) ^ (j + 1)))
      change _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) * ENNReal.ofReal (A * (1 / 4 : ℝ) ^ j) at hh
      refine hh.trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), pow_succ]
      congr 1
      calc
        (2 : ℝ) ^ j * 2 * (A * (1 / 4 : ℝ) ^ j) =
            2 * A * ((2 : ℝ) ^ j * (1 / 4 : ℝ) ^ j) := by ring
        _ = _ := by rw [← mul_pow]; norm_num
    _ = ENNReal.ofReal (4 * A) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1
      ring

private theorem exists_rpow_exp_bound (p d : ℝ) (hp : 0 ≤ p) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → x ^ p * Real.exp (-d * x) ≤ K := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p d hd).eventually
      (Iio_mem_nhds zero_lt_one))
  refine ⟨max 1 ((max 1 T) ^ p), zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  by_cases hTx : T ≤ x
  · exact (hT x hTx).le.trans (le_max_left _ _)
  · have hx0 := zero_le_one.trans hx
    have hpow := Real.rpow_le_rpow hx0 ((le_of_not_ge hTx).trans (le_max_right 1 T)) hp
    have he : Real.exp (-d * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hx0)
    exact (mul_le_mul hpow he (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)).trans
      (by simpa only [mul_one] using le_max_right 1 ((max 1 T) ^ p))

private theorem exists_exp_dyadic_bound {d γ : ℝ} (hd : 0 < d) (hγ : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → ∀ j : ℕ,
      Real.exp (-d * u * ((2 : ℝ) ^ j) ^ γ) ≤
        K * Real.exp (-(d / 2) * u) * (1 / 4 : ℝ) ^ j := by
  obtain ⟨K, hK, hE⟩ := exists_rpow_exp_bound (2 / γ) (d / 2) (by positivity) (half_pos hd)
  refine ⟨K, hK, fun u hu j => ?_⟩
  let t := (2 : ℝ) ^ j
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht0 := zero_le_one.trans ht
  have hx := Real.one_le_rpow ht hγ.le
  have hp : (t ^ γ) ^ (2 / γ) = t ^ 2 := by
    rw [← Real.rpow_mul ht0, ← mul_div_assoc, mul_div_cancel_left₀ _ hγ.ne', Real.rpow_two]
  have hEt := hE (t ^ γ) hx
  rw [hp] at hEt
  have hs : u + t ^ γ ≤ 2 * (u * t ^ γ) := by
    have hux := le_mul_of_one_le_right (zero_le_one.trans hu) hx
    have hxu := le_mul_of_one_le_left (Real.rpow_nonneg ht0 γ) hu
    linarith
  have he : -(d / 2) * u + -(d / 2) * t ^ γ ≥ -d * u * t ^ γ := by
    linarith only [mul_le_mul_of_nonneg_left hs (half_pos hd).le]
  have ht2 : (t ^ 2)⁻¹ = (1 / 4 : ℝ) ^ j := by
    dsimp [t]
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← inv_pow]
    norm_num
  change Real.exp (-d * u * t ^ γ) ≤ K * Real.exp (-(d / 2) * u) * (1 / 4 : ℝ) ^ j
  rw [← ht2]
  calc
    _ ≤ Real.exp (-(d / 2) * u + -(d / 2) * t ^ γ) := Real.exp_le_exp.mpr he
    _ ≤ K * Real.exp (-(d / 2) * u) * (t ^ 2)⁻¹ := by
      rw [Real.exp_add]
      calc
        _ = Real.exp (-(d / 2) * u) *
            ((t ^ 2 * Real.exp (-(d / 2) * t ^ γ)) * (t ^ 2)⁻¹) := by
          field_simp [ne_of_gt (zero_lt_one.trans_le ht)]
        _ ≤ _ := by
          calc
            _ ≤ Real.exp (-(d / 2) * u) * (K * (t ^ 2)⁻¹) := by
              gcongr
            _ = _ := by ring

private theorem offSpine_middle_lintegral {μ : PMF ℕ} {α b K : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hb : 0 < b) (hK : 0 < K)
    (hpot : ∀ x y : ℝ, 0 < y → y ≤ x →
      (inverseNorming a x : ℝ) ≤ K * (x / y) ^ b * (inverseNorming a y : ℝ))
    {ν : Measure ℕ} [IsFiniteMeasure ν] {X Y A L : ℝ} (hY : 0 < Y) (hA : 0 ≤ A)
    {n : ℕ} (hL : 0 ≤ L) (hnI : (n : ℝ) ≤ L * (inverseNorming a X : ℝ))
    (hprob : ∀ j : ℕ, Y ≤ X →
      (2 : ℝ) ^ j ≤ (inverseNorming a X : ℝ) / (inverseNorming a Y : ℝ) →
      ν.real {k | (k : ℝ) ≤ K ^ (1 / b) * X / ((2 : ℝ) ^ j) ^ (1 / b)} ≤
        A * (1 / 4 : ℝ) ^ j) :
    (∫⁻ k : ℕ, if Y ≤ (k : ℝ) ∧ (k : ℝ) ≤ X then
        ENNReal.ofReal ((n : ℝ) / (inverseNorming a (k : ℝ) : ℝ)) else 0 ∂ν) ≤
        ENNReal.ofReal (L * (4 * A)) := by
  let I := fun (x : ℝ) => (inverseNorming a x : ℝ)
  let r := fun (k : ℕ) => I X / I (k : ℝ)
  let S : Set ℕ := {k | Y ≤ (k : ℝ) ∧ (k : ℝ) ≤ X}
  have hp (x : ℝ) : 0 < I x := by
    have h1 : (1 : ℝ) ≤ I x := by
      change (1 : ℝ) ≤ (inverseNorming a x : ℝ)
      exact_mod_cast one_le_inverseNorming a x
    linarith
  have hr (k : ℕ) (hk : k ∈ S) : 1 ≤ r k :=
    (one_le_div (hp _)).2 (by
      change (inverseNorming a (k : ℝ) : ℝ) ≤ (inverseNorming a X : ℝ)
      exact_mod_cast inverseNorming_mono h hk.2)
  have hprob' (j : ℕ) :
      ν {k | k ∈ S ∧ (2 : ℝ) ^ j ≤ r k} ≤ ENNReal.ofReal (A * (1 / 4 : ℝ) ^ j) := by
    let t := (2 : ℝ) ^ j
    let E : Set ℕ := {k | k ∈ S ∧ t ≤ r k}
    change ν E ≤ _
    by_cases hE : E.Nonempty
    · obtain ⟨k, hk⟩ := hE
      have hupper : t ≤ I X / I Y :=
        hk.2.trans (div_le_div_of_nonneg_left (hp _).le (hp _)
          (by
            change (inverseNorming a Y : ℝ) ≤ (inverseNorming a (k : ℝ) : ℝ)
            exact_mod_cast inverseNorming_mono h hk.1.1))
      have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
      have hsub : E ⊆ {k | (k : ℝ) ≤ K ^ (1 / b) * X / t ^ (1 / b)} := by
        intro k hk
        have hk0 := hY.trans_le hk.1.1
        have hpot' : t ≤ K * (X / (k : ℝ)) ^ b :=
          le_of_mul_le_mul_right
            (((le_div_iff₀ (hp _)).1 hk.2).trans (hpot X k hk0 hk.1.2)) (hp _)
        exact inverseNorming_threshold hk0 hk.1.2 hb hK (zero_lt_one.trans_le ht) hpot'
      have hmass := hprob j (hk.1.1.trans hk.1.2) hupper
      refine (measure_mono hsub).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hmass
    · simp [Set.not_nonempty_iff_eq_empty.mp hE]
  rw [ENNReal.ofReal_mul hL]
  apply le_trans (b := ENNReal.ofReal L *
    (∫⁻ k, S.indicator (fun k => ENNReal.ofReal (r k)) k ∂ν))
  · rw [← lintegral_const_mul _ (measurable_of_countable _)]
    apply lintegral_mono
    intro k
    change (if k ∈ S then ENNReal.ofReal ((n : ℝ) / I (k : ℝ)) else 0) ≤
      ENNReal.ofReal L * S.indicator (fun k => ENNReal.ofReal (r k)) k
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk, Set.indicator_of_mem hk, ← ENNReal.ofReal_mul hL]
      dsimp [r]
      rw [← mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hnI (hp _).le)
    · rw [ite_eq_right hk, Set.indicator_of_notMem hk, mul_zero]
  · exact mul_le_mul_right (dyadic_lintegral_bound ν r hr hA hprob') _


private theorem exists_norming_power_bound {μ : PMF ℕ} {α δ : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hδ : 0 < δ) (hδα : δ < α) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 1 ≤ n → (a n) ^ δ ≤ L * (n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_norming_rpow_div h hδ hδα).eventually (Iio_mem_nhds zero_lt_one))
  let A := max 1 (a N)
  let L := max 1 (A ^ δ)
  refine ⟨L, zero_lt_one.trans_le (le_max_left _ _), fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hNn : N ≤ n
  · have hN' := ((div_lt_iff₀ hn0).1 (hN n hNn)).le
    exact hN'.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (A ^ δ)) hn0.le)
  · have haA : a n ≤ A := (h.monotone (by omega : n ≤ N)).trans (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Real.rpow_le_rpow (h.pos n hn).le haA hδ.le).trans
      ((le_max_right 1 (A ^ δ)).trans
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) h1))

private theorem offSpine_generation_growth {A L u δ : ℝ} {g n : ℕ}
    (hδ : 1 < δ) (hL : 0 < L) (hA : 0 < A) (hn : 1 ≤ n)
    (hpow : A ^ δ ≤ L * (n : ℝ)) (hu : 2 ≤ u) (huA : u ≤ A)
    (hg : (2 * g : ℝ) * A = u * n) :
    u ^ δ ≤ (2 * L) * (g : ℝ) ∧
      (n : ℝ) ^ (1 - 1 / δ) ≤ L ^ (1 / δ) * (g : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 < u := by linarith
  have hd0 : 0 < δ := zero_lt_one.trans hδ
  have huA' : u ^ (δ - 1) * A ≤ L * (n : ℝ) := by
    have h1 := Real.rpow_le_rpow hu0.le huA (sub_nonneg.mpr hδ.le)
    have hh := mul_le_mul_of_nonneg_right h1 hA.le
    have hmul : A ^ (δ - 1) * A = A ^ δ := by
      conv_lhs => arg 2; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hA, sub_add_cancel]
    exact hh.trans (hmul.le.trans hpow)
  refine ⟨?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hA
    calc
      u ^ δ * A = u * (u ^ (δ - 1) * A) := by
        have hmul : u ^ (δ - 1) * u = u ^ δ := by
          conv_lhs => arg 2; rw [← Real.rpow_one u]
          rw [← Real.rpow_add hu0, sub_add_cancel]
        rw [← hmul]
        ring
      _ ≤ u * (L * (n : ℝ)) := mul_le_mul_of_nonneg_left huA' hu0.le
      _ = (2 * L) * (g : ℝ) * A := by linear_combination -L * hg
  · have hA' := Real.rpow_le_rpow (Real.rpow_nonneg hA.le δ) hpow (one_div_pos.mpr hd0).le
    rw [← Real.rpow_mul hA.le, mul_one_div_cancel hd0.ne', Real.rpow_one,
      Real.mul_rpow hL.le hn0.le] at hA'
    have hnG : (n : ℝ) ≤ (g : ℝ) * A := by
      have hh := mul_le_mul_of_nonneg_right hu hn0.le
      linarith only [hh, hg]
    rw [Real.rpow_sub hn0, Real.rpow_one]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)).2
    exact hnG.trans (by
      calc
        (g : ℝ) * A ≤ (g : ℝ) * (L ^ (1 / δ) * (n : ℝ) ^ (1 / δ)) := by gcongr
        _ = _ := by ring)

private theorem exists_offSpine_low_window {μ : PMF ℕ} {α δ c η : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hδ : 1 < δ) (hδα : δ < α) (hc : 0 < c) (hη : 0 < η)
    {P : ℕ → ℝ → ℝ}
    (hchern : ∀ (g : ℕ) (s z : ℝ), 0 < s → s < η →
      P g z ≤ Real.exp (s * z - (g : ℝ) * c * s * truncSecondMoment (stepLaw μ) (1 / s))) :
    ∃ c₀ C d : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < d ∧
      ∀ (n g : ℕ) (u : ℝ), 1 ≤ n → 2 ≤ u → u ≤ a n →
        (2 * g : ℝ) * a n = u * n →
        (n : ℝ) * P g (c₀ * u * n / a n) ≤ C * Real.exp (-d * u ^ δ) := by
  let K := truncSecondMoment (stepLaw μ)
  obtain ⟨m, _, hm, _, hM⟩ := exists_normalizer_moment_bounds h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hM.and (eventually_ge_atTop 1))
  let j := max N 1
  have hj : 1 ≤ j := le_max_right _ _
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have ha := h.pos j hj
  let s := min (η / 2) (1 / a j)
  have hs : 0 < s := lt_min (half_pos hη) (one_div_pos.mpr ha)
  have hsa : a j ≤ 1 / s := by
    apply (le_div_iff₀ hs).2
    have hh := (le_div_iff₀ ha).1 (min_le_right (η / 2) (1 / a j))
    simpa only [mul_comm] using hh
  have hk : 0 < K (1 / s) :=
    (show 0 < m * (a j) ^ 2 / (j : ℝ) by positivity).trans_le
      ((hN j (le_max_left _ _)).1.1.trans (GaussianBranch.truncSecondMoment_mono hsa))
  let c₀ := c * K (1 / s) / 4
  let D := c * s * K (1 / s) / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨L, hL, hpow⟩ := exists_norming_power_bound h (zero_lt_one.trans hδ) hδα
  let p := 1 - 1 / δ
  have hp : 0 < p := sub_pos.mpr ((div_lt_one (by linarith)).2 hδ)
  obtain ⟨B, hB, hExp⟩ := exists_rpow_exp_bound (1 / p) (D / 2) (by positivity) (half_pos hD)
  let A := (L ^ (1 / δ)) ^ (1 / p)
  have hA : 0 < A := by dsimp [A]; positivity
  let d := D / (4 * L)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨c₀, A * B, d, hc₀, mul_pos hA hB, hd, ?_⟩
  intro n g u hn hu huA hg
  have han := h.pos n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsη : s < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hcap : c₀ * u * n / a n = 2 * c₀ * (g : ℝ) := by
    apply (div_eq_iff han.ne').2
    linear_combination -c₀ * hg
  have hprob := hchern g s (2 * c₀ * (g : ℝ)) hs hsη
  change P g (2 * c₀ * (g : ℝ)) ≤
    Real.exp (s * (2 * c₀ * (g : ℝ)) - (g : ℝ) * c * s * K (1 / s)) at hprob
  have hexp : s * (2 * c₀ * (g : ℝ)) - (g : ℝ) * c * s * K (1 / s) =
      -D * (g : ℝ) := by dsimp [c₀, D]; ring
  rw [hexp] at hprob
  rw [hcap]
  have ⟨hgu, hgn⟩ := offSpine_generation_growth hδ hL han hn (hpow n hn) hu huA hg
  have hg1 : (1 : ℝ) ≤ g := by
    have hgp : (0 : ℝ) < g :=
      (pos_of_mul_pos_right ((Real.rpow_pos_of_pos (by linarith : 0 < u) δ).trans_le hgu)
        (by positivity : 0 ≤ 2 * L))
    have hgnat : 0 < g := by exact_mod_cast hgp
    exact_mod_cast hgnat
  change (n : ℝ) ^ p ≤ L ^ (1 / δ) * (g : ℝ) at hgn
  have hnA := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le p) hgn (one_div_pos.mpr hp).le
  rw [← Real.rpow_mul hn0.le, mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hL.le _) (Nat.cast_nonneg _)] at hnA
  have huD : d * u ^ δ ≤ (D / 2) * (g : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hgu hd.le
    have hd' : d * (2 * L) = D / 2 := by dsimp [d]; field_simp; norm_num
    rwa [← mul_assoc, hd'] at hh
  calc
    (n : ℝ) * P g (2 * c₀ * (g : ℝ)) ≤ (n : ℝ) * Real.exp (-D * (g : ℝ)) :=
      mul_le_mul_of_nonneg_left hprob hn0.le
    _ = ((n : ℝ) * Real.exp (-(D / 2) * (g : ℝ))) *
        Real.exp (-(D / 2) * (g : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (A * B) * Real.exp (-d * u ^ δ) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith only [huD])) (Real.exp_nonneg _)
        (by positivity)
      calc
        _ ≤ (A * (g : ℝ) ^ (1 / p)) * Real.exp (-(D / 2) * (g : ℝ)) :=
          mul_le_mul_of_nonneg_right hnA (Real.exp_nonneg _)
        _ ≤ A * B := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hExp g hg1) hA.le


private theorem offSpine_split_lintegral {a : ℕ → ℝ} (ν : Measure ℕ) [IsFiniteMeasure ν]
    (n : ℕ) (X Y : ℝ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hlo : (n : ℝ) * ν.real {k | (k : ℝ) ≤ Y} ≤ B₁)
    (hmid : (∫⁻ k : ℕ, if Y ≤ (k : ℝ) ∧ (k : ℝ) ≤ X then
        ENNReal.ofReal ((n : ℝ) / (inverseNorming a (k : ℝ) : ℝ)) else 0 ∂ν) ≤
          ENNReal.ofReal B₂) :
    (n : ℝ≥0∞) * (∫⁻ k : ℕ, (if (k : ℝ) ≤ X then
      ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ)) else 0) ∂ν) ≤
        ENNReal.ofReal (B₁ + B₂) := by
  let S : Set ℕ := {k | (k : ℝ) ≤ Y}
  let lo := S.indicator (fun _ => (n : ℝ≥0∞))
  let mid : ℕ → ℝ≥0∞ := fun k => if Y ≤ (k : ℝ) ∧ (k : ℝ) ≤ X then
    ENNReal.ofReal ((n : ℝ) / (inverseNorming a (k : ℝ) : ℝ)) else 0
  have hlo' : (∫⁻ k, lo k ∂ν) ≤ ENNReal.ofReal B₁ := by
    rw [show lo = S.indicator _ by rfl, lintegral_indicator MeasurableSet.of_discrete,
      lintegral_const, Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (measure_ne_top ν S),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal hlo
  rw [← lintegral_const_mul _ (measurable_of_countable _)]
  calc
    _ ≤ ∫⁻ k, lo k + mid k ∂ν := by
      apply lintegral_mono
      intro k
      by_cases hkX : (k : ℝ) ≤ X
      · by_cases hkY : (k : ℝ) ≤ Y
        · have hI : (1 : ℝ) ≤ (inverseNorming a (k : ℝ) : ℝ) := by
            exact_mod_cast one_le_inverseNorming a (k : ℝ)
          change (n : ℝ≥0∞) * (if (k : ℝ) ≤ X then _ else _) ≤ _
          rw [ite_eq_left hkX]
          apply le_trans (b := lo k)
          · have hkS : k ∈ S := hkY
            rw [show lo k = (n : ℝ≥0∞) from Set.indicator_of_mem hkS _]
            have hI' := ENNReal.ofReal_le_ofReal
              (div_le_self (by norm_num : (0 : ℝ) ≤ 1) hI)
            simpa only [ENNReal.ofReal_one, mul_one] using mul_le_mul_right hI' (n : ℝ≥0∞)
          · exact le_self_add
        · have hYX : Y ≤ (k : ℝ) ∧ (k : ℝ) ≤ X := ⟨le_of_lt (lt_of_not_ge hkY), hkX⟩
          change (n : ℝ≥0∞) * (if (k : ℝ) ≤ X then _ else _) ≤ lo k + mid k
          rw [ite_eq_left hkX, show mid k = _ from ite_eq_left hYX,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_one_div]
          exact le_add_self
      · change (n : ℝ≥0∞) * (if (k : ℝ) ≤ X then _ else _) ≤ lo k + mid k
        rw [ite_eq_right hkX, mul_zero]
        exact zero_le
    _ = (∫⁻ k, lo k ∂ν) + (∫⁻ k, mid k ∂ν) :=
      lintegral_add_left (measurable_of_countable lo) mid
    _ ≤ ENNReal.ofReal B₁ + ENNReal.ofReal B₂ := add_le_add hlo' hmid
    _ = _ := (ENNReal.ofReal_add hB₁ hB₂).symm

end BGW.Spine.OffSpineAux
