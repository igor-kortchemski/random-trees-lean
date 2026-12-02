/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.TailTransfer

/-!
# Scale selection and transport for generating-function attraction
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.StableTrees.Attraction.GeneratingFunctionSourceAuxScale

open BGW.Analysis.RegularVariation (SlowlyVarying)

private theorem exists_scale_roots {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ioi 1))
    (htop : Tendsto φ atTop atTop) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ (∀ n, 2 ≤ r n) ∧
      ∀ᶠ n in atTop, φ (r n) = n := by
  have hroot : ∀ n : ℕ, (n : ℝ) ≥ φ 2 → ∃ x, 2 ≤ x ∧ φ x = n := by
    intro n hn
    obtain ⟨y, hy, hy1⟩ := ((htop.eventually_ge_atTop (max (φ 2) (n))).and
      (eventually_gt_atTop (max 2 ((n : ℝ) + 1)))).exists
    have hyφ : max (φ 2) (n : ℝ) ≤ φ y := hy
    have hy2 : 2 ≤ y := (le_max_left 2 ((n : ℝ) + 1)).trans hy1.le
    have hc : ContinuousOn φ (Icc (2 : ℝ) y) :=
      hcont.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1
    have hmem : (n : ℝ) ∈ Icc (φ 2) (φ y) := ⟨hn, (le_max_right _ _).trans hyφ⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hy2 hc hmem
    exact ⟨x, hx.1, hfx⟩
  let r : ℕ → ℝ := fun n => if h : φ 2 ≤ n then Classical.choose (hroot n h) else 2
  have hr2 : ∀ n, 2 ≤ r n := by
    intro n
    by_cases h : φ 2 ≤ n
    · simp only [r, h, ↓reduceDIte]
      exact (Classical.choose_spec (hroot n h)).1
    · simp [r, h]
  have hreq : ∀ᶠ n in atTop, φ (r n) = n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (φ 2)] with n hn
    have hrdef : r n = Classical.choose (hroot n hn) := by
      simp only [r, hn, ↓reduceDIte]
    rw [hrdef]
    exact (Classical.choose_spec (hroot n hn)).2
  refine ⟨r, ?_, hr2, hreq⟩
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (f := φ) (K := Icc 2 (max 2 M))
    (hcont.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (φ 2) (C + 1))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hreq
  refine ⟨max K N, fun n hnN => ?_⟩
  have hn := hK n ((le_max_left K N).trans hnN)
  have hnN' : N ≤ n := (le_max_right K N).trans hnN
  by_contra hnM
  have hφ2n : φ 2 ≤ (n : ℝ) := (le_max_left _ _).trans (hN.trans (by exact_mod_cast hnN'))
  have hr : r n ∈ Icc (2 : ℝ) (max 2 M) :=
    ⟨hr2 n, le_max_of_le_right (le_of_not_ge hnM)⟩
  have hle : (n : ℝ) ≤ C := by
    have hc := hC ⟨r n, hr, rfl⟩
    rwa [hn] at hc
  have hlt0 : C + 1 ≤ (n : ℝ) :=
    (le_max_right (φ 2) (C + 1)).trans (hN.trans (by exact_mod_cast hnN'))
  have hlt : C < (n : ℝ) := by linarith
  exact (not_le.2 hlt) hle

private theorem transfer_scale_relation {α : ℝ} {L : ℝ → ℝ} {r A : ℕ → ℝ}
    (hmeas : Measurable L) (hnn : ∀ x, 0 < x → 0 ≤ L x) (hL : SlowlyVarying L)
    (hr : Tendsto r atTop atTop) (hA : Tendsto A atTop atTop)
    (hratio : Tendsto (fun n => A n / r n) atTop (𝓝 1))
    (hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * L (r n))) :
    Asymptotics.IsEquivalent atTop (fun n => A n ^ α) (fun n => (n : ℝ) * L (A n)) := by
  have hr1 : ∀ᶠ n in atTop, 1 < r n := hr.eventually_gt_atTop 1
  have hA1 : ∀ᶠ n in atTop, 1 < A n := hA.eventually_gt_atTop 1
  have hden : ∀ᶠ n : ℕ in atTop, (n : ℝ) * L (r n) ≠ 0 := by
    have hX := TailTransfer.eventually_pos_of_slowlyVarying' hnn hL
    filter_upwards [hr.eventually hX, eventually_ne_atTop 0] with n hn hn0
    exact mul_ne_zero (Nat.cast_ne_zero.2 hn0) hn.ne'
  have hs := (Asymptotics.isEquivalent_iff_tendsto_one hden).1 hrL
  have hu : Tendsto (fun n : ℕ => L (A n) / L (r n)) atTop (𝓝 1) := by
    have h := TailTransfer.slow_ratio_tendsto hmeas hnn hL one_pos hr hratio
    apply h.congr'
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have hprod := (hratio.rpow_const (p := α) (Or.inl one_ne_zero)).mul hs |>.mul
    (hu.inv₀ one_ne_zero)
  simp only [Real.one_rpow, inv_one, mul_one] at hprod
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hprod.congr'
  filter_upwards [hr1, hA1, hden] with n hn hAn hDn
  have hr0 : 0 < r n := by linarith
  have hA0 : 0 < A n := by linarith
  have hLr : L (r n) ≠ 0 := (mul_ne_zero_iff.1 hDn).2
  have hrpow : r n ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
  simp only [Pi.div_apply]
  rw [Real.div_rpow hA0.le hr0.le]
  field_simp [hLr, hrpow]

end BGW.StableTrees.Attraction.GeneratingFunctionSourceAuxScale
