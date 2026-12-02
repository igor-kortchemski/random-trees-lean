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

This module studies the first-order system obtained from the critical `d`-ary travelling-wave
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

private theorem exists_abs_bound_u0_zero (f : ℝ → ℝ) (hf : Continuous f) (u0 : ℝ) :
    ∃ K : ℝ, ∀ u ∈ Set.Icc u0 0, |f u| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hf.abs.continuousOn
  exact ⟨K, fun u hu => hK (Set.mem_image_of_mem _ hu)⟩

/-- The nonlinearity `N_d(h) = (1-h)^d - 1 + d*h` in the critical `d`-ary wave system. -/
def criticalDaryWaveNonlinearity (d : ℕ) (h : ℝ) : ℝ :=
  (1 - h) ^ d - 1 + (d : ℝ) * h

/-- On `[0,1]`, the wave nonlinearity is nonnegative and bounded by `C(d,2)*h^2`.
The proof is a polynomial identity in `d`, not a finite list of numerical cases. -/
private theorem criticalDaryWaveNonlinearity_nonneg_le (d : ℕ) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ criticalDaryWaveNonlinearity d h ∧
      criticalDaryWaveNonlinearity d h ≤ (Nat.choose d 2 : ℝ) * h ^ 2 := by
  induction d with
  | zero => simp [criticalDaryWaveNonlinearity]
  | succ d ih =>
      have hh : 0 ≤ 1 - h := by linarith
      have heq : criticalDaryWaveNonlinearity (d + 1) h =
          (1 - h) * criticalDaryWaveNonlinearity d h + (d : ℝ) * h ^ 2 := by
        simp only [criticalDaryWaveNonlinearity, pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      have hc : (Nat.choose (d + 1) 2 : ℝ) = (Nat.choose d 2 : ℝ) + (d : ℝ) := by
        rw [Nat.choose_succ_succ]
        simp [add_comm]
      have hC : 0 ≤ (Nat.choose d 2 : ℝ) * h ^ 2 := by positivity
      rw [heq, hc]
      constructor
      · exact add_nonneg (mul_nonneg hh ih.1) (by positivity)
      · have hi := mul_le_mul_of_nonneg_left ih.2 hh
        nlinarith [mul_nonneg hC h0]

/-- A nonnegative solution of the critical `d`-ary wave system has a finite nonnegative slope and
bounded remainder at minus infinity. The zero solution is included. Since `h → 0`, the
polynomial bounds apply eventually with `h ≤ 1`. The general critical quadratic implies
`κ' = exp(-u)*N_d(h)/(d-1)` for
`κ = exp(-u)*(ρ*p-(ρ+d-1)*h)/(d-1)`. -/
theorem criticalDaryWave_asymptotics (d : ℕ) (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hρd : ρ ^ 2 + 2 * ((d : ℝ) - 1) * ρ - ((d : ℝ) - 1) = 0)
    {p h : ℝ → ℝ}
    (hp : ∀ u, HasDerivAt p
      ((p u - (d : ℝ) * h u + criticalDaryWaveNonlinearity d (h u)) / ρ) u)
    (hh : ∀ u, HasDerivAt h ((ρ / ((d : ℝ) - 1)) * (p u - h u)) u)
    (h0 : ∀ u, 0 ≤ h u) (hlim : Tendsto h atBot (𝓝 0)) :
    ∃ A : ℝ, 0 ≤ A ∧
      Tendsto (fun u => Real.exp (-u) *
        (p u - (p u - (d : ℝ) * h u + criticalDaryWaveNonlinearity d (h u)) / ρ)) atBot
        (𝓝 (((ρ + (d : ℝ) - 1) / ρ) * A)) ∧
      ∃ C : ℝ, ∀ u ≤ 0,
        |Real.exp (-u) * p u + ((ρ + (d : ℝ) - 1) / ρ) * A * u| ≤ C := by
  let k : ℝ → ℝ := fun u => Real.exp (-u) * h u
  have hm : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd' : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  let M : ℝ := (Nat.choose d 2 : ℝ) / ((d : ℝ) - 1)
  let κ : ℝ → ℝ := fun u => Real.exp (-u) *
    (ρ * p u - (ρ + (d : ℝ) - 1) * h u) / ((d : ℝ) - 1)
  let q : ℝ → ℝ := fun u => Real.exp (-u) * criticalDaryWaveNonlinearity d (h u) /
    ((d : ℝ) - 1)
  have hM0 : 0 ≤ M := div_nonneg (by positivity) hm.le
  have hk0 (u : ℝ) : 0 ≤ k u := mul_nonneg (Real.exp_pos _).le (h0 u)
  have hk (u : ℝ) : HasDerivAt k (κ u) u := by
    change HasDerivAt (fun x => Real.exp (-x) * h x) (κ u) u
    have hd := (hasDerivAt_id u).neg.exp.mul (hh u)
    simp only [Pi.neg_apply, id_eq] at hd
    change HasDerivAt (fun x => Real.exp (-x) * h x) _ u at hd
    convert hd using 1
    dsimp [κ]
    field_simp [hm.ne']
    ring
  have hexp_mul (u : ℝ) : Real.exp u * (Real.exp (-u) * h u) ^ 2 =
      Real.exp (-u) * h u ^ 2 := by
    calc
      Real.exp u * (Real.exp (-u) * h u) ^ 2 =
          (Real.exp u * Real.exp (-u)) * (Real.exp (-u) * h u ^ 2) := by ring
      _ = Real.exp (-u) * h u ^ 2 := by rw [← Real.exp_add]; simp
  have hκ (u : ℝ) : HasDerivAt κ (q u) u := by
    change HasDerivAt (fun x => Real.exp (-x) *
      (ρ * p x - (ρ + (d : ℝ) - 1) * h x) / ((d : ℝ) - 1)) (q u) u
    have hi := (((hp u).const_mul ρ).sub
      ((hh u).const_mul (ρ + (d : ℝ) - 1))).div_const ((d : ℝ) - 1)
    have hd := (hasDerivAt_id u).neg.exp.mul hi
    simp only [Pi.neg_apply, Pi.sub_apply, id_eq] at hd
    convert hd using 1
    case e'_8 =>
      funext x
      simp only [Pi.mul_apply]
      ring
    case e'_9 =>
      dsimp [q]
      field_simp [hρ.ne', hm.ne']
      let c : ℝ := p u - h u
      linear_combination c * hρd
  let δ : ℝ := 1 / (16 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hev : ∀ᶠ u in atBot, h u ≤ δ :=
    (hlim.eventually (gt_mem_nhds hδ)).mono fun _ hu => hu.le
  obtain ⟨a, ha⟩ := eventually_atBot.1 hev
  let u0 := min a 0
  have hu00 : u0 ≤ 0 := min_le_right _ _
  have hsmall {u : ℝ} (hu : u ≤ u0) : h u ≤ δ :=
    ha u (hu.trans (min_le_left _ _))
  have hδ_one : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity : (0 : ℝ) < 16 * (M + 1))]
    linarith
  have hsmall_one {u : ℝ} (hu : u ≤ u0) : h u ≤ 1 := (hsmall hu).trans hδ_one
  have hsmall_scaled {u : ℝ} (hu : u ≤ u0) : M * h u ≤ 1 / 16 := by
    have hi := mul_le_mul_of_nonneg_left (hsmall hu) hM0
    calc M * h u ≤ M * δ := hi
      _ ≤ 1 / 16 := by
        have hle : M / (M + 1) ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < M + 1)).2 (by linarith)
        calc
          M * δ = (M / (M + 1)) / 16 := by
            dsimp [δ]
            field_simp [(by positivity : M + 1 ≠ 0)]
          _ ≤ 1 / 16 := by gcongr
  have hexp_sq (u : ℝ) : Real.exp u * k u ^ 2 = h u * k u := by
    rw [hexp_mul]
    dsimp [k]
    ring
  have hq0 {u : ℝ} (hu : u ≤ u0) : 0 ≤ q u := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (criticalDaryWaveNonlinearity_nonneg_le d (h0 u) (hsmall_one hu)).1) hm.le
  have hq_scaled {u : ℝ} (hu : u ≤ u0) : q u ≤ M * Real.exp u * k u ^ 2 := by
    have hn := (criticalDaryWaveNonlinearity_nonneg_le d (h0 u) (hsmall_one hu)).2
    dsimp [q, M]
    calc Real.exp (-u) * criticalDaryWaveNonlinearity d (h u) / ((d : ℝ) - 1)
        ≤ Real.exp (-u) * ((Nat.choose d 2 : ℝ) * h u ^ 2) / ((d : ℝ) - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le) hm.le
      _ = (Nat.choose d 2 : ℝ) / ((d : ℝ) - 1) * Real.exp u * k u ^ 2 := by
          dsimp [k]
          calc
            Real.exp (-u) * ((Nat.choose d 2 : ℝ) * h u ^ 2) / ((d : ℝ) - 1) =
                (Nat.choose d 2 : ℝ) / ((d : ℝ) - 1) * (Real.exp (-u) * h u ^ 2) := by
              ring
            _ = (Nat.choose d 2 : ℝ) / ((d : ℝ) - 1) *
                (Real.exp u * (Real.exp (-u) * h u) ^ 2) := by rw [hexp_mul]
            _ = (Nat.choose d 2 : ℝ) / ((d : ℝ) - 1) * Real.exp u *
                (Real.exp (-u) * h u) ^ 2 := by ring
  have hq_le {u : ℝ} (hu : u ≤ u0) : q u ≤ k u / 16 := by
    calc q u ≤ M * Real.exp u * k u ^ 2 := hq_scaled hu
      _ = M * (Real.exp u * k u ^ 2) := by ring
      _ = M * (h u * k u) := by rw [hexp_sq]
      _ = M * h u * k u := by ring
      _ ≤ (1 / 16) * k u := mul_le_mul_of_nonneg_right (hsmall_scaled hu) (hk0 u)
      _ = k u / 16 := by ring
  have hκ_mono : MonotoneOn κ (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hκ
    exact fun u hu => hq0 hu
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
    have hF_eq : -q u - κ u / 4 - F u / 4 = k u / 16 - q u := by
      dsimp [F]
      ring
    rw [hF_eq]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hq_le hu))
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
  have hq_bound {u : ℝ} (hu : u ≤ u0) : q u ≤ M * R ^ 2 * Real.exp (u / 2) := by
    have hsq : k u ^ 2 ≤ (R * Real.exp (-u / 4)) ^ 2 :=
      (sq_le_sq₀ (hk0 u) (mul_nonneg hR0 (Real.exp_pos _).le)).2 (hk_bound hu)
    have he : Real.exp u * (Real.exp (-u / 4)) ^ 2 = Real.exp (u / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
      ring
    calc q u ≤ M * Real.exp u * k u ^ 2 := hq_scaled hu
      _ ≤ M * Real.exp u * (R * Real.exp (-u / 4)) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hM0 (Real.exp_pos _).le)
      _ = M * R ^ 2 * (Real.exp u * (Real.exp (-u / 4)) ^ 2) := by ring
      _ = M * R ^ 2 * Real.exp (u / 2) := by rw [he]
  let J : ℝ → ℝ := fun u => -κ u + 2 * M * R ^ 2 * Real.exp (u / 2)
  have hJ (u : ℝ) : HasDerivAt J (-q u + M * R ^ 2 * Real.exp (u / 2)) u := by
    dsimp [J]
    have he := ((hasDerivAt_id u).div_const 2).exp
    have hd := (hκ u).neg.add (he.const_mul (2 * M * R ^ 2))
    simp only [id_eq] at hd
    change HasDerivAt (fun x => -κ x + 2 * M * R ^ 2 * Real.exp (x / 2)) _ u at hd
    convert hd using 1; ring
  have hJ_mono : MonotoneOn J (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hJ
    intro u hu
    have hq' := hq_bound hu
    linarith
  let B := κ u0 - 2 * M * R ^ 2 * Real.exp (u0 / 2)
  have hB_endpoint : B ≤ κ u0 := by
    dsimp [B]
    nlinarith [mul_nonneg (mul_nonneg hM0 (sq_nonneg R)) (Real.exp_pos (u0 / 2)).le]
  have hκ_lower_left {u : ℝ} (hu : u ≤ u0) : B ≤ κ u := by
    have hj := hJ_mono (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    dsimp [J] at hj
    dsimp [B]
    nlinarith [mul_nonneg (mul_nonneg hM0 (sq_nonneg R)) (Real.exp_pos (u / 2)).le]
  let κtilde : ℝ → ℝ := fun u => κ (min u u0)
  have hκtilde_mono : Monotone κtilde := by
    intro u v huv
    by_cases hv : v ≤ u0
    · have hu : u ≤ u0 := huv.trans hv
      change κ (min u u0) ≤ κ (min v u0)
      rw [min_eq_left hu, min_eq_left hv]
      exact hκ_mono (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr hv) huv
    · have hv0 : u0 ≤ v := le_of_not_ge hv
      by_cases hu : u ≤ u0
      · change κ (min u u0) ≤ κ (min v u0)
        rw [min_eq_left hu, min_eq_right hv0]
        exact hκ_mono (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
      · have hu0 : u0 ≤ u := le_of_not_ge hu
        change κ (min u u0) ≤ κ (min v u0)
        rw [min_eq_right hu0, min_eq_right hv0]
  have hκtilde_lower (u : ℝ) : B ≤ κtilde u := by
    change B ≤ κ (min u u0)
    exact hκ_lower_left (min_le_right _ _)
  let L := ⨅ u, κtilde u
  have hLtildelim : Tendsto κtilde atBot (𝓝 L) := by
    apply tendsto_atBot_ciInf hκtilde_mono
    refine ⟨B, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hκtilde_lower u
  have hLlim : Tendsto κ atBot (𝓝 L) := by
    apply hLtildelim.congr'
    filter_upwards [eventually_le_atBot u0] with u hu
    simp only [κtilde, min_eq_left hu]
  have hL_nonpos : L ≤ 0 := by
    by_contra hn
    have hLpos : 0 < L := lt_of_not_ge hn
    have hevL : ∀ᶠ u in atBot, L / 2 < κ u :=
      hLlim.eventually (Ioi_mem_nhds (half_lt_self hLpos))
    obtain ⟨a0, ha0⟩ := eventually_atBot.1 hevL
    let a1 := min a0 u0
    have ha1 {u : ℝ} (hu : u ≤ a1) : L / 2 < κ u :=
      ha0 u (hu.trans (min_le_left _ _))
    let w : ℝ → ℝ := fun u => k u - (L / 2) * u
    have hw (u : ℝ) : HasDerivAt w (κ u - L / 2) u := by
      dsimp [w]
      have hd := (hk u).sub ((hasDerivAt_id u).const_mul (L / 2))
      change HasDerivAt (fun x => k x - (L / 2) * x) _ u at hd
      convert hd using 1; ring
    have hw_mono : MonotoneOn w (Set.Iic a1) := by
      apply monotoneOn_Iic_of_hasDerivAt_nonneg a1 hw
      intro u hu
      linarith [ha1 hu]
    let Mw := w a1
    let u := min a1 ((-|Mw| - 1) / (L / 2))
    have hu1 : u ≤ a1 := min_le_left _ _
    have hu2 : u ≤ (-|Mw| - 1) / (L / 2) := min_le_right _ _
    have hwle := hw_mono (Set.mem_Iic.mpr hu1) (Set.mem_Iic.mpr le_rfl) hu1
    change w u ≤ Mw at hwle
    dsimp [w] at hwle
    have hlin : (L / 2) * u ≤ -|Mw| - 1 := by
      have hmul := (le_div_iff₀ (half_pos hLpos)).1 hu2
      nlinarith
    nlinarith [hk0 u, le_abs_self Mw]
  have hL_le_left {u : ℝ} (hu : u ≤ u0) : L ≤ κ u := by
    simpa only [κtilde, min_eq_left hu] using hκtilde_mono.le_of_tendsto hLtildelim u
  have hexp_half : Tendsto (fun u : ℝ => Real.exp (u / 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2))
  have hq_lim : Tendsto q atBot (𝓝 0) := by
    apply squeeze_zero' ((eventually_le_atBot u0).mono fun u hu => hq0 hu)
    · filter_upwards [eventually_le_atBot u0] with u hu
      exact hq_bound hu
    · simpa using hexp_half.const_mul (M * R ^ 2)
  let E : ℝ → ℝ := fun u => 2 * M * R ^ 2 * Real.exp (u / 2) - κ u + L
  have hE (u : ℝ) : HasDerivAt E (M * R ^ 2 * Real.exp (u / 2) - q u) u := by
    dsimp [E]
    have he := ((hasDerivAt_id u).div_const 2).exp
    have hd := ((he.const_mul (2 * M * R ^ 2)).sub (hκ u)).add_const L
    simp only [id_eq] at hd
    change HasDerivAt (fun x => 2 * M * R ^ 2 * Real.exp (x / 2) - κ x + L) _ u at hd
    convert hd using 1; ring
  have hE_mono : MonotoneOn E (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hE
    intro u hu
    linarith [hq_bound hu]
  have hElim : Tendsto E atBot (𝓝 0) := by
    have ht := ((hexp_half.const_mul (2 * M * R ^ 2)).sub hLlim).add_const L
    simpa [E] using ht
  have hκ_error {u : ℝ} (hu : u ≤ u0) :
      κ u - L ≤ 2 * M * R ^ 2 * Real.exp (u / 2) := by
    have hE0 : 0 ≤ E u := by
      apply le_of_tendsto hElim
      filter_upwards [eventually_le_atBot u] with v hv
      exact hE_mono (Set.mem_Iic.mpr (hv.trans hu)) (Set.mem_Iic.mpr hu) hv
    dsimp [E] at hE0
    linarith
  have hI1 (u : ℝ) : Real.exp (-u) *
      (p u - (p u - (d : ℝ) * h u + criticalDaryWaveNonlinearity d (h u)) / ρ) =
      -(((d : ℝ) - 1) * (1 - ρ) / ρ ^ 2) * κ u - ((d : ℝ) - 1) * q u / ρ := by
    dsimp [κ, q]
    field_simp [hρ.ne', hm.ne']
    linear_combination h u * hρd
  have hratio : ((d : ℝ) - 1) * (1 - ρ) / ρ ^ 2 =
      (ρ + (d : ℝ) - 1) / ρ := by
    field_simp [hρ.ne']
    linear_combination -hρd
  have hfirst : Tendsto (fun u => Real.exp (-u) *
      (p u - (p u - (d : ℝ) * h u + criticalDaryWaveNonlinearity d (h u)) / ρ)) atBot
      (𝓝 (((ρ + (d : ℝ) - 1) / ρ) * (-L))) := by
    have ht := (hLlim.const_mul (-(((d : ℝ) - 1) * (1 - ρ) / ρ ^ 2))).sub
      ((hq_lim.const_mul ((d : ℝ) - 1)).div_const ρ)
    have ht' : Tendsto (fun u => -(((d : ℝ) - 1) * (1 - ρ) / ρ ^ 2) * κ u -
        ((d : ℝ) - 1) * q u / ρ) atBot (𝓝 (((ρ + (d : ℝ) - 1) / ρ) * (-L))) := by
      simpa only [zero_div, sub_zero, neg_div, hratio, neg_mul, mul_neg, mul_zero] using ht
    apply ht'.congr'
    filter_upwards [] with u
    exact (hI1 u).symm
  let w : ℝ → ℝ := fun u => k u - L * u
  have hw (u : ℝ) : HasDerivAt w (κ u - L) u := by
    dsimp [w]
    have hd := (hk u).sub ((hasDerivAt_id u).const_mul L)
    change HasDerivAt (fun x => k x - L * x) _ u at hd
    convert hd using 1; ring
  have hw_mono : MonotoneOn w (Set.Iic u0) := by
    apply monotoneOn_Iic_of_hasDerivAt_nonneg u0 hw
    intro u hu
    exact sub_nonneg.mpr (hL_le_left hu)
  let r : ℝ → ℝ := fun u => w u - 4 * M * R ^ 2 * Real.exp (u / 2)
  have hr (u : ℝ) : HasDerivAt r (κ u - L - 2 * M * R ^ 2 * Real.exp (u / 2)) u := by
    dsimp [r]
    have he := ((hasDerivAt_id u).div_const 2).exp
    have hd := (hw u).sub (he.const_mul (4 * M * R ^ 2))
    simp only [id_eq] at hd
    change HasDerivAt (fun x => w x - 4 * M * R ^ 2 * Real.exp (x / 2)) _ u at hd
    convert hd using 1; ring
  have hr_anti : AntitoneOn r (Set.Iic u0) := by
    apply antitoneOn_Iic_of_hasDerivAt_nonpos u0 hr
    intro u hu
    linarith [hκ_error hu]
  have hw_lower_left {u : ℝ} (hu : u ≤ u0) :
      w u0 - 4 * M * R ^ 2 * Real.exp (u0 / 2) ≤ w u := by
    have hr' := hr_anti (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    dsimp [r] at hr'
    nlinarith [mul_nonneg (mul_nonneg hM0 (sq_nonneg R)) (Real.exp_pos (u / 2)).le]
  let B0 := w u0 - 4 * M * R ^ 2 * Real.exp (u0 / 2)
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun u => (hw u).continuousAt
  obtain ⟨Kw, hKw⟩ := exists_abs_bound_u0_zero w hwc u0
  have hw_abs {u : ℝ} (hu : u ≤ 0) : |w u| ≤ |B0| + |w u0| + Kw := by
    by_cases hu0 : u ≤ u0
    · have huw := hw_mono (Set.mem_Iic.mpr hu0) (Set.mem_Iic.mpr le_rfl) hu0
      have hul := hw_lower_left hu0
      apply abs_le.2
      constructor <;> nlinarith [neg_abs_le B0, le_abs_self (w u0),
        abs_nonneg B0, abs_nonneg (w u0), hKw u0 ⟨le_rfl, hu00⟩]
    · have hu0' : u0 ≤ u := le_of_not_ge hu0
      have h := hKw u ⟨hu0', hu⟩
      nlinarith [abs_nonneg B0, abs_nonneg (w u0)]
  have hκc : Continuous κ := continuous_iff_continuousAt.mpr fun u => (hκ u).continuousAt
  obtain ⟨Kκ, hKκ⟩ := exists_abs_bound_u0_zero κ hκc u0
  have hκ_abs {u : ℝ} (hu : u ≤ 0) : |κ u| ≤ |L| + |κ u0| + Kκ := by
    by_cases hu0 : u ≤ u0
    · have huκ := hκ_mono (Set.mem_Iic.mpr hu0) (Set.mem_Iic.mpr le_rfl) hu0
      have hLκ := hL_le_left hu0
      apply abs_le.2
      constructor <;> nlinarith [neg_abs_le L, le_abs_self (κ u0),
        abs_nonneg L, abs_nonneg (κ u0), hKκ u0 ⟨le_rfl, hu00⟩]
    · have hu0' : u0 ≤ u := le_of_not_ge hu0
      have h := hKκ u ⟨hu0', hu⟩
      nlinarith [abs_nonneg L, abs_nonneg (κ u0)]
  have hI2 (u : ℝ) : Real.exp (-u) * p u =
      (ρ + (d : ℝ) - 1) / ρ * k u + ((d : ℝ) - 1) / ρ * κ u := by
    dsimp [κ, k]
    field_simp [hρ.ne', hm.ne']
    ring
  have hmain_eq (u : ℝ) : Real.exp (-u) * p u +
      (ρ + (d : ℝ) - 1) / ρ * (-L) * u =
      (ρ + (d : ℝ) - 1) / ρ * w u + ((d : ℝ) - 1) / ρ * κ u := by
    rw [hI2]
    dsimp [w]
    ring
  refine ⟨-L, neg_nonneg.mpr hL_nonpos, hfirst,
    |(ρ + (d : ℝ) - 1) / ρ| * (|B0| + |w u0| + Kw) +
      |((d : ℝ) - 1) / ρ| * (|L| + |κ u0| + Kκ), ?_⟩
  intro u hu
  rw [hmain_eq]
  calc
    |(ρ + (d : ℝ) - 1) / ρ * w u + ((d : ℝ) - 1) / ρ * κ u| ≤
        |(ρ + (d : ℝ) - 1) / ρ * w u| + |((d : ℝ) - 1) / ρ * κ u| := by
      simpa only [Real.norm_eq_abs] using norm_add_le
        ((ρ + (d : ℝ) - 1) / ρ * w u) (((d : ℝ) - 1) / ρ * κ u)
    _ = |(ρ + (d : ℝ) - 1) / ρ| * |w u| + |((d : ℝ) - 1) / ρ| * |κ u| := by
      simp only [abs_mul]
    _ ≤ |(ρ + (d : ℝ) - 1) / ρ| * (|B0| + |w u0| + Kw) +
        |((d : ℝ) - 1) / ρ| * (|L| + |κ u0| + Kκ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hw_abs hu) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hκ_abs hu) (abs_nonneg _))


end BGW.BranchingRandomWalk
