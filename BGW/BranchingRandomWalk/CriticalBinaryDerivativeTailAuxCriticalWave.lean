/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Asymptotics of the model-free critical travelling wave

This module studies the first-order system obtained from the critical binary travelling-wave
equation, without any probabilistic assumptions.
-/

noncomputable section

open Filter
open scoped Topology

@[expose] public section

namespace BGW.BranchingRandomWalk

private theorem monotoneOn_Iic_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (a : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ≤ a, 0 ≤ f' x) :
    MonotoneOn f (Set.Iic a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic a)
  · exact fun x _ => (hf x).continuousAt.continuousWithinAt
  · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x).deriv]
    exact hf' x (Set.mem_Iio.mp (by simpa only [interior_Iic] using hx)).le

private theorem antitoneOn_Iic_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} (a : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ≤ a, f' x ≤ 0) :
    AntitoneOn f (Set.Iic a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Iic a)
  · exact fun x _ => (hf x).continuousAt.continuousWithinAt
  · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x).deriv]
    exact hf' x (Set.mem_Iio.mp (by simpa only [interior_Iic] using hx)).le

/-- A nonnegative solution of the critical binary wave system has a finite nonnegative slope and a
bounded remainder at minus infinity. This includes the zero solution. -/
theorem criticalWave_asymptotics {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 + 2 * ρ - 1 = 0)
    {p h : ℝ → ℝ}
    (hp : ∀ u, HasDerivAt p ((p u - 2 * h u + h u ^ 2) / ρ) u)
    (hh : ∀ u, HasDerivAt h (ρ * (p u - h u)) u)
    (h0 : ∀ u, 0 ≤ h u) (hlim : Tendsto h atBot (𝓝 0)) :
    ∃ A : ℝ, 0 ≤ A ∧
      Tendsto (fun u => Real.exp (-u) * (p u - (p u - 2 * h u + h u ^ 2) / ρ)) atBot
        (𝓝 ((1 + ρ) / ρ * A)) ∧
      ∃ C : ℝ, ∀ u ≤ 0, |Real.exp (-u) * p u + (1 + ρ) / ρ * A * u| ≤ C := by
  let k : ℝ → ℝ := fun u => Real.exp (-u) * h u
  let κ : ℝ → ℝ := fun u => Real.exp (-u) * (ρ * p u - (1 + ρ) * h u)
  let q : ℝ → ℝ := fun u => Real.exp u * k u ^ 2
  have hk0 (u : ℝ) : 0 ≤ k u := mul_nonneg (Real.exp_pos _).le (h0 u)
  have hq0 (u : ℝ) : 0 ≤ q u := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hk (u : ℝ) : HasDerivAt k (κ u) u := by
    change HasDerivAt (fun x => Real.exp (-x) * h x) (κ u) u
    have hd := (hasDerivAt_id u).neg.exp.mul (hh u)
    simp only [Pi.neg_apply, id_eq] at hd
    change HasDerivAt (fun x => Real.exp (-x) * h x) _ u at hd
    convert hd using 1
    dsimp [κ]
    ring
  have hexp_mul (u : ℝ) : Real.exp u * (Real.exp (-u) * h u) ^ 2 =
      Real.exp (-u) * h u ^ 2 := by
    calc
      Real.exp u * (Real.exp (-u) * h u) ^ 2 =
          (Real.exp u * Real.exp (-u)) * (Real.exp (-u) * h u ^ 2) := by ring
      _ = Real.exp (-u) * h u ^ 2 := by rw [← Real.exp_add]; simp
  have hκ (u : ℝ) : HasDerivAt κ (q u) u := by
    change HasDerivAt (fun x => Real.exp (-x) * (ρ * p x - (1 + ρ) * h x)) (q u) u
    have hd := ((hasDerivAt_id u).neg.exp.mul
      (((hp u).const_mul ρ).sub ((hh u).const_mul (1 + ρ))))
    simp only [Pi.neg_apply, Pi.sub_apply, id_eq] at hd
    change HasDerivAt (fun x => Real.exp (-x) * (ρ * p x - (1 + ρ) * h x)) _ u at hd
    convert hd using 1
    dsimp [q, k]
    rw [hexp_mul]
    field_simp [hρ.ne']
    linear_combination (p u - h u) * hρ2
  have hκ_mono : Monotone κ := by
    apply monotone_of_hasDerivAt_nonneg hκ
    exact fun u => hq0 u
  have hev : ∀ᶠ u in atBot, h u ≤ 1 / 16 :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).mono
      fun _ hu => hu.le
  obtain ⟨a, ha⟩ := eventually_atBot.1 hev
  let u0 := min a 0
  have hsmall {u : ℝ} (hu : u ≤ u0) : h u ≤ 1 / 16 :=
    ha u (hu.trans (min_le_left _ _))
  have hq_eq (u : ℝ) : q u = h u * k u := by
    dsimp [q]
    rw [hexp_mul]
    dsimp [k]
    ring
  let F : ℝ → ℝ := fun u => -κ u - k u / 4
  let G : ℝ → ℝ := fun u => Real.exp (-u / 4) * F u
  have hF (u : ℝ) : HasDerivAt F (-q u - κ u / 4) u := by
    dsimp [F]
    convert (hκ u).neg.sub ((hk u).div_const 4) using 1
  have hG (u : ℝ) : HasDerivAt G
      (Real.exp (-u / 4) * (-q u - κ u / 4 - F u / 4)) u := by
    change HasDerivAt (fun x => Real.exp (-x / 4) * F x) _ u
    have hd := ((hasDerivAt_id u).neg.div_const 4).exp.mul (hF u)
    simp only [Pi.neg_apply, id_eq] at hd
    change HasDerivAt (fun x => Real.exp (-x / 4) * F x) _ u at hd
    convert hd using 1; ring
  have hG_mono : MonotoneOn G (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hG
    intro u hu
    have hq_le : q u ≤ k u / 16 := by
      rw [hq_eq]
      convert mul_le_mul_of_nonneg_right (hsmall hu) (hk0 u) using 1; ring
    have hF_eq : -q u - κ u / 4 - F u / 4 = k u / 16 - q u := by
      dsimp [F]
      ring
    rw [hF_eq]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hq_le)
  let C0 := max (F u0) 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hF_bound {u : ℝ} (hu : u ≤ u0) : F u ≤ C0 := by
    have hg := hG_mono (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    have hmul := mul_le_mul_of_nonneg_right hg (Real.exp_pos (u / 4)).le
    have hid : (Real.exp (-u / 4) * F u) * Real.exp (u / 4) = F u := by
      calc
        (Real.exp (-u / 4) * F u) * Real.exp (u / 4) =
            (Real.exp (-u / 4) * Real.exp (u / 4)) * F u := by ring
        _ = F u := by
          rw [← Real.exp_add, show -u / 4 + u / 4 = 0 by ring, Real.exp_zero, one_mul]
    have hid0 : (Real.exp (-u0 / 4) * F u0) * Real.exp (u / 4) =
        Real.exp ((u - u0) / 4) * F u0 := by
      calc
        (Real.exp (-u0 / 4) * F u0) * Real.exp (u / 4) =
            (Real.exp (-u0 / 4) * Real.exp (u / 4)) * F u0 := by ring
        _ = Real.exp ((u - u0) / 4) * F u0 := by rw [← Real.exp_add]; congr 2; ring
    change G u * Real.exp (u / 4) ≤ G u0 * Real.exp (u / 4) at hmul
    dsimp only [G] at hmul
    rw [hid, hid0] at hmul
    calc
      F u ≤ Real.exp ((u - u0) / 4) * F u0 := hmul
      _ ≤ Real.exp ((u - u0) / 4) * C0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ C0 := by
        have he : Real.exp ((u - u0) / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        simpa using mul_le_mul_of_nonneg_right he hC0
  let H : ℝ → ℝ := fun u => Real.exp (u / 4) * (k u + 4 * C0)
  have hH (u : ℝ) : HasDerivAt H
      (Real.exp (u / 4) * (κ u + (k u + 4 * C0) / 4)) u := by
    change HasDerivAt (fun x => Real.exp (x / 4) * (k x + 4 * C0)) _ u
    have hd := ((hasDerivAt_id u).div_const 4).exp.mul ((hk u).add_const (4 * C0))
    simp only [id_eq] at hd
    change HasDerivAt (fun x => Real.exp (x / 4) * (k x + 4 * C0)) _ u at hd
    convert hd using 1; ring
  have hH_mono : MonotoneOn H (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hH
    intro u hu
    have hF' := hF_bound hu
    dsimp [F] at hF'
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  let R := H u0
  have hR0 : 0 ≤ R := by
    dsimp [R, H]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (hk0 _) (by positivity))
  have hk_scaled {u : ℝ} (hu : u ≤ u0) : k u * Real.exp (u / 4) ≤ R := by
    have hh' := hH_mono (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    change H u ≤ R at hh'
    calc
      k u * Real.exp (u / 4) ≤ H u := by
        dsimp [H]
        nlinarith [mul_nonneg (Real.exp_pos (u / 4)).le hC0]
      _ ≤ R := hh'
  have hk_bound {u : ℝ} (hu : u ≤ u0) : k u ≤ R * Real.exp (-u / 4) := by
    have he : R * Real.exp (-u / 4) = R / Real.exp (u / 4) := by
      calc
        R * Real.exp (-u / 4) = R * (Real.exp (u / 4))⁻¹ := by
          congr 1
          rw [show -u / 4 = -(u / 4) by ring, Real.exp_neg]
        _ = R / Real.exp (u / 4) := by rfl
    rw [he]
    exact (le_div_iff₀ (Real.exp_pos _)).2 (hk_scaled hu)
  have hq_bound {u : ℝ} (hu : u ≤ u0) : q u ≤ R ^ 2 * Real.exp (u / 2) := by
    have hsq : k u ^ 2 ≤ (R * Real.exp (-u / 4)) ^ 2 :=
      (sq_le_sq₀ (hk0 u) (mul_nonneg hR0 (Real.exp_pos _).le)).2 (hk_bound hu)
    have he : Real.exp u * (Real.exp (-u / 4)) ^ 2 = Real.exp (u / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
      ring
    calc
      q u ≤ Real.exp u * (R * Real.exp (-u / 4)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = R ^ 2 * (Real.exp u * (Real.exp (-u / 4)) ^ 2) := by ring
      _ = R ^ 2 * Real.exp (u / 2) := by rw [he]
  let J : ℝ → ℝ := fun u => -κ u + 2 * R ^ 2 * Real.exp (u / 2)
  have hJ (u : ℝ) : HasDerivAt J (-q u + R ^ 2 * Real.exp (u / 2)) u := by
    dsimp [J]
    have he := ((hasDerivAt_id u).div_const 2).exp
    have hd := (hκ u).neg.add (he.const_mul (2 * R ^ 2))
    simp only [id_eq] at hd
    change HasDerivAt (fun x => -κ x + 2 * R ^ 2 * Real.exp (x / 2)) _ u at hd
    convert hd using 1; ring
  have hJ_mono : MonotoneOn J (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hJ
    intro u hu
    have hq' := hq_bound hu
    linarith
  let B := κ u0 - 2 * R ^ 2 * Real.exp (u0 / 2)
  have hB_endpoint : B ≤ κ u0 := by
    dsimp [B]
    nlinarith [mul_nonneg (sq_nonneg R) (Real.exp_pos (u0 / 2)).le]
  have hκ_lower (u : ℝ) : B ≤ κ u := by
    by_cases hu : u ≤ u0
    · have hj := hJ_mono (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
      dsimp [J] at hj
      dsimp [B]
      nlinarith [mul_nonneg (sq_nonneg R) (Real.exp_pos (u / 2)).le]
    · exact hB_endpoint.trans (hκ_mono (le_of_not_ge hu))
  let L := ⨅ u, κ u
  have hLlim : Tendsto κ atBot (𝓝 L) := by
    apply tendsto_atBot_ciInf hκ_mono
    refine ⟨B, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hκ_lower u
  have hL_nonpos : L ≤ 0 := by
    by_contra hn
    have hLpos : 0 < L := lt_of_not_ge hn
    have hevL : ∀ᶠ u in atBot, L / 2 < κ u :=
      hLlim.eventually (Ioi_mem_nhds (half_lt_self hLpos))
    obtain ⟨a1, ha1⟩ := eventually_atBot.1 hevL
    let w : ℝ → ℝ := fun u => k u - (L / 2) * u
    have hw (u : ℝ) : HasDerivAt w (κ u - L / 2) u := by
      dsimp [w]
      have hd := (hk u).sub ((hasDerivAt_id u).const_mul (L / 2))
      change HasDerivAt (fun x => k x - (L / 2) * x) _ u at hd
      convert hd using 1; ring
    have hw_mono : MonotoneOn w (Set.Iic a1) := by
      apply monotoneOn_Iic_of_hasDerivAt_nonneg a1 hw
      intro u hu
      linarith [ha1 u hu]
    let M := w a1
    let u := min a1 ((-|M| - 1) / (L / 2))
    have hu1 : u ≤ a1 := min_le_left _ _
    have hu2 : u ≤ (-|M| - 1) / (L / 2) := min_le_right _ _
    have hwle := hw_mono (Set.mem_Iic.mpr hu1) (Set.mem_Iic.mpr le_rfl) hu1
    change w u ≤ M at hwle
    dsimp [w] at hwle
    have hlin : (L / 2) * u ≤ -|M| - 1 := by
      have hmul := (le_div_iff₀ (half_pos hLpos)).1 hu2
      nlinarith
    nlinarith [hk0 u, le_abs_self M]
  have hL_le (u : ℝ) : L ≤ κ u := hκ_mono.le_of_tendsto hLlim u
  have hexp_half : Tendsto (fun u : ℝ => Real.exp (u / 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2))
  have hq_lim : Tendsto q atBot (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hq0)
    · filter_upwards [eventually_le_atBot u0] with u hu
      exact hq_bound hu
    · simpa using hexp_half.const_mul (R ^ 2)
  let E : ℝ → ℝ := fun u => 2 * R ^ 2 * Real.exp (u / 2) - κ u + L
  have hE (u : ℝ) : HasDerivAt E (R ^ 2 * Real.exp (u / 2) - q u) u := by
    dsimp [E]
    have he := ((hasDerivAt_id u).div_const 2).exp
    have hd := ((he.const_mul (2 * R ^ 2)).sub (hκ u)).add_const L
    simp only [id_eq] at hd
    change HasDerivAt (fun x => 2 * R ^ 2 * Real.exp (x / 2) - κ x + L) _ u at hd
    convert hd using 1; ring
  have hE_mono : MonotoneOn E (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hE
    intro u hu
    linarith [hq_bound hu]
  have hElim : Tendsto E atBot (𝓝 0) := by
    have ht := ((hexp_half.const_mul (2 * R ^ 2)).sub hLlim).add_const L
    simpa [E] using ht
  have hκ_error {u : ℝ} (hu : u ≤ u0) :
      κ u - L ≤ 2 * R ^ 2 * Real.exp (u / 2) := by
    have hE0 : 0 ≤ E u := by
      apply le_of_tendsto hElim
      filter_upwards [eventually_le_atBot u] with v hv
      exact hE_mono (Set.mem_Iic.mpr (hv.trans hu)) (Set.mem_Iic.mpr hu) hv
    dsimp [E] at hE0
    linarith
  have hI1 (u : ℝ) : Real.exp (-u) *
      (p u - (p u - 2 * h u + h u ^ 2) / ρ) =
      -(1 - ρ) / ρ ^ 2 * κ u - q u / ρ := by
    dsimp [κ, q, k]
    rw [hexp_mul]
    field_simp [hρ.ne']
    linear_combination h u * hρ2
  have hratio : (1 - ρ) / ρ ^ 2 = (1 + ρ) / ρ := by
    field_simp [hρ.ne']
    linear_combination -hρ2
  have hfirst : Tendsto (fun u => Real.exp (-u) *
      (p u - (p u - 2 * h u + h u ^ 2) / ρ)) atBot
      (𝓝 ((1 + ρ) / ρ * (-L))) := by
    have ht := (hLlim.const_mul (-(1 - ρ) / ρ ^ 2)).sub (hq_lim.div_const ρ)
    have ht' : Tendsto (fun u => -(1 - ρ) / ρ ^ 2 * κ u - q u / ρ) atBot
        (𝓝 ((1 + ρ) / ρ * (-L))) := by
      simpa only [zero_div, sub_zero, neg_div, hratio, neg_mul, mul_neg] using ht
    apply ht'.congr'
    filter_upwards [] with u
    exact (hI1 u).symm
  let w : ℝ → ℝ := fun u => k u - L * u
  have hw (u : ℝ) : HasDerivAt w (κ u - L) u := by
    dsimp [w]
    have hd := (hk u).sub ((hasDerivAt_id u).const_mul L)
    change HasDerivAt (fun x => k x - L * x) _ u at hd
    convert hd using 1; ring
  have hw_mono : Monotone w := by
    apply monotone_of_hasDerivAt_nonneg hw
    intro u
    exact sub_nonneg.mpr (hL_le u)
  let r : ℝ → ℝ := fun u => w u - 4 * R ^ 2 * Real.exp (u / 2)
  have hr (u : ℝ) : HasDerivAt r (κ u - L - 2 * R ^ 2 * Real.exp (u / 2)) u := by
    dsimp [r]
    have he := ((hasDerivAt_id u).div_const 2).exp
    have hd := (hw u).sub (he.const_mul (4 * R ^ 2))
    simp only [id_eq] at hd
    change HasDerivAt (fun x => w x - 4 * R ^ 2 * Real.exp (x / 2)) _ u at hd
    convert hd using 1; ring
  have hr_anti : AntitoneOn r (Set.Iic u0) := by
    apply antitoneOn_Iic_of_hasDerivAt_nonpos u0 hr
    intro u hu
    linarith [hκ_error hu]
  have hw_lower_left {u : ℝ} (hu : u ≤ u0) :
      w u0 - 4 * R ^ 2 * Real.exp (u0 / 2) ≤ w u := by
    have hr' := hr_anti (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    dsimp [r] at hr'
    nlinarith [mul_nonneg (sq_nonneg R) (Real.exp_pos (u / 2)).le]
  let B0 := w u0 - 4 * R ^ 2 * Real.exp (u0 / 2)
  have hw_lower (u : ℝ) : B0 ≤ w u := by
    by_cases hu : u ≤ u0
    · exact hw_lower_left hu
    · have huw := hw_mono (le_of_not_ge hu)
      have hnonneg : 0 ≤ 4 * R ^ 2 * Real.exp (u0 / 2) := by positivity
      dsimp [B0]
      linarith
  have hw_abs {u : ℝ} (hu : u ≤ 0) : |w u| ≤ |B0| + |w 0| := by
    have huw := hw_mono hu
    have hul := hw_lower u
    apply abs_le.2
    constructor
    · nlinarith [neg_abs_le B0, abs_nonneg (w 0)]
    · nlinarith [le_abs_self (w 0), abs_nonneg B0]
  have hκ_abs {u : ℝ} (hu : u ≤ 0) : |κ u| ≤ |L| + |κ 0| := by
    have huκ := hκ_mono hu
    have hLκ := hL_le u
    apply abs_le.2
    constructor <;> nlinarith [neg_abs_le L, le_abs_self (κ 0), abs_nonneg L, abs_nonneg (κ 0)]
  have hI2 (u : ℝ) : Real.exp (-u) * p u = (1 + ρ) / ρ * k u + κ u / ρ := by
    dsimp [κ, k]
    field_simp [hρ.ne']
    ring
  have hmain_eq (u : ℝ) : Real.exp (-u) * p u + (1 + ρ) / ρ * (-L) * u =
      (1 + ρ) / ρ * w u + κ u / ρ := by
    rw [hI2]
    dsimp [w]
    ring
  refine ⟨-L, neg_nonneg.mpr hL_nonpos, hfirst,
    |(1 + ρ) / ρ| * (|B0| + |w 0|) + (|L| + |κ 0|) / ρ, ?_⟩
  intro u hu
  rw [hmain_eq]
  calc
    |(1 + ρ) / ρ * w u + κ u / ρ| ≤ |(1 + ρ) / ρ * w u| + |κ u / ρ| := by
      simpa only [Real.norm_eq_abs] using norm_add_le ((1 + ρ) / ρ * w u) (κ u / ρ)
    _ = |(1 + ρ) / ρ| * |w u| + |κ u| / ρ := by
      simp only [abs_mul, abs_div, abs_of_pos hρ]
    _ ≤ |(1 + ρ) / ρ| * (|B0| + |w 0|) + (|L| + |κ 0|) / ρ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hw_abs hu) (abs_nonneg _))
        (div_le_div_of_nonneg_right (hκ_abs hu) hρ.le)

end BGW.BranchingRandomWalk
