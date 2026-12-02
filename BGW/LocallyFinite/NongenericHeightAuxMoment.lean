/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxSize
public import BGW.LocallyFinite.NongenericHeightAuxSurvival

/-! Truncation for the conditioned real height moments. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

lemma power_mean_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    {r C : ℝ} (hr : 0 ≤ r) (hC : 1 ≤ C)
    (hP : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P n))
    (hbounded : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂P n, 0 ≤ X n x ∧ X n x ≤ n)
    (hprob : ∀ δ > 0, Tendsto (fun n => (P n).real {x | δ ≤ |X n x - 1|}) atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n : ℝ) ^ r * (P n).real {x | C < X n x}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, X n x ^ r ∂P n) atTop (𝓝 1) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ContinuousAt (fun z : ℝ => z ^ r) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (ε / 3) (by positivity)
  have hs0 : Tendsto (fun n => (C ^ r + 1) * (P n).real {x | δ ≤ |X n x - 1|})
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (hprob δ hδ).const_mul (C ^ r + 1)
  have hf0 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ r * (P n).real {x | C < X n x}))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hlarge.const_mul (2 : ℝ)
  have hsmall := hs0.eventually_lt_const (show 0 < ε / 3 by positivity)
  have hfar := hf0.eventually_lt_const (show 0 < ε / 3 by positivity)
  filter_upwards [hP, hbounded, eventually_ge_atTop (1 : ℕ), hsmall, hfar]
    with n hp hb hn hs hf
  let _ := hp
  let A : Set Ω := {x | δ ≤ |X n x - 1|}
  let B : Set Ω := {x | C < X n x}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((hX n).sub_const 1))
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hX n)
  let f : Ω → ℝ := fun x => X n x ^ r - 1
  let u : Ω → ℝ := A.indicator (fun _ => C ^ r + 1)
  let v : Ω → ℝ := B.indicator (fun _ => 2 * (n : ℝ) ^ r)
  have hfi : Integrable f (P n) := by
    apply (integrable_const ((n : ℝ) ^ r + 1)).mono'
    · exact (((hX n).pow_const r).sub_const 1).aestronglyMeasurable
    · filter_upwards [hb] with x hx
      change ‖X n x ^ r - 1‖ ≤ (n : ℝ) ^ r + 1
      rw [Real.norm_eq_abs, abs_le]
      have hpos := Real.rpow_nonneg hx.1 r
      have hle := Real.rpow_le_rpow hx.1 hx.2 hr
      constructor <;> linarith
  have hui : Integrable u (P n) := (integrable_const _).indicator hA
  have hvi : Integrable v (P n) := (integrable_const _).indicator hB
  have hbound : ∀ᵐ x ∂P n, |f x| ≤ ε / 3 + u x + v x := by
    filter_upwards [hb] with x hx
    have hu0 : 0 ≤ u x := by
      by_cases hu : x ∈ A
      · change 0 ≤ A.indicator (fun _ => C ^ r + 1) x
        rw [Set.indicator_of_mem hu]
        exact add_nonneg (Real.rpow_nonneg (zero_le_one.trans hC) _) zero_le_one
      · simp [u, hu]
    have hv0 : 0 ≤ v x := by
      by_cases hv : x ∈ B <;> simp [v, hv, Real.rpow_nonneg (Nat.cast_nonneg n)]
    by_cases hv : x ∈ B
    · have hle := Real.rpow_le_rpow hx.1 hx.2 hr
      have hpos := Real.rpow_nonneg hx.1 r
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn1 := Real.one_le_rpow hnR hr
      rw [show v x = 2 * (n : ℝ) ^ r by simp [v, hv], abs_le]
      dsimp [f]
      constructor <;> linarith
    · by_cases hu : x ∈ A
      · have hxC : X n x ≤ C := le_of_not_gt hv
        have hle := Real.rpow_le_rpow hx.1 hxC hr
        have hpos := Real.rpow_nonneg hx.1 r
        have hC0 : 0 ≤ C ^ r := Real.rpow_nonneg (zero_le_one.trans hC) _
        rw [show u x = C ^ r + 1 by simp [u, hu], abs_le]
        dsimp [f]
        constructor <;> linarith
      · have hd : |X n x - 1| < δ := lt_of_not_ge hu
        have hh := hclose (show dist (X n x) 1 < δ by rwa [Real.dist_eq])
        simp only [Real.dist_eq, Real.one_rpow] at hh
        exact hh.le.trans (by linarith)
  have hint := integral_mono_ae hfi.abs (((integrable_const _).add hui).add hvi) hbound
  change (∫ x, |f x| ∂P n) ≤ ∫ x, ε / 3 + u x + v x ∂P n at hint
  have hev : (∫ x, ε / 3 + u x + v x ∂P n) =
      ε / 3 + (P n).real A * (C ^ r + 1) + (P n).real B * (2 * (n : ℝ) ^ r) := by
    have hconst : Integrable (fun _ : Ω => ε / 3) (P n) := integrable_const _
    calc
      _ = (∫ x, ε / 3 + u x ∂P n) + ∫ x, v x ∂P n :=
        integral_add (hconst.add hui) hvi
      _ = _ := by
        rw [integral_add hconst hui]
        simp only [u, v, integral_const, probReal_univ, one_mul,
          integral_indicator_const _ hA, integral_indicator_const _ hB, smul_eq_mul]
  rw [hev] at hint
  have hZ : Integrable (fun x => X n x ^ r) (P n) := by
    apply (integrable_const ((n : ℝ) ^ r)).mono'
    · exact ((hX n).pow_const r).aestronglyMeasurable
    · filter_upwards [hb] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
      exact Real.rpow_le_rpow hx.1 hx.2 hr
  have hdiff : (∫ x, f x ∂P n) = (∫ x, X n x ^ r ∂P n) - 1 := by
    change (∫ x, X n x ^ r - 1 ∂P n) = _
    rw [integral_sub hZ (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, ← hdiff]
  refine (abs_integral_le_integral_abs (f := f) (μ := P n)).trans_lt (hint.trans_lt ?_)
  change (C ^ r + 1) * (P n).real A < ε / 3 at hs
  change 2 * ((n : ℝ) ^ r * (P n).real B) < ε / 3 at hf
  linarith

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}

lemma conditioned_survival_high_moment (h : IsNongenericLaw μ θ L) {γ m : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) (hγ : m = 1 - γ) (r : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ r *
        ((bienaymeLaw μ)[|sizeEvent n]).real
          (survivalEvent ⌊C * (Real.log n / -Real.log m)⌋₊))
        atTop (𝓝 0) := by
  have hm0 := hm ▸ h.mean_pos
  have hm1 := hm ▸ h.mean_lt_one
  have hd := neg_pos.mpr (Real.log_neg hm0 hm1)
  let C := max 1 (r + θ + 4)
  have hC : 1 ≤ C := le_max_left _ _
  have hθ : r + θ + 3 - C < 0 := by dsimp [C]; linarith [le_max_right 1 (r + θ + 4)]
  refine ⟨C, hC, ?_⟩
  obtain ⟨_, _, htail⟩ := heightTail_geometric h
  have hsize := size_mass_polynomial_lower h (hm.trans hγ)
  have hlim : Tendsto (fun n : ℕ => m⁻¹ * (n : ℝ) ^ (r + θ + 3 - C)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, neg_neg] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hθ)).comp
        tendsto_natCast_atTop_atTop).const_mul m⁻¹
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
  filter_upwards [hsize, eventually_ge_atTop (1 : ℕ)] with n hs hn
  let a := Real.log n / -Real.log m
  let b := ⌊C * a⌋₊
  let M := (bienaymeLaw μ).real (sizeEvent n)
  let q := (heightTail μ b).toReal
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : 0 < M := (Real.rpow_pos_of_pos hnR _).trans_le hs
  have hcond : ((bienaymeLaw μ)[|sizeEvent n]).real (survivalEvent b) ≤ q / M := by
    rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_sizeEvent n),
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (by
        dsimp only [q]
        rw [heightTail_eq_measure_survivalEvent]
        exact measureReal_mono Set.inter_subset_right)
      (inv_nonneg.mpr hM.le)
  have hpow : m ^ b ≤ m⁻¹ * (n : ℝ) ^ (-C) := by
    rw [← Real.rpow_natCast]
    have he : m⁻¹ * (n : ℝ) ^ (-C) = m ^ (C * a - 1) := by
      rw [Real.rpow_sub hm0, Real.rpow_one, Real.rpow_def_of_pos hm0,
        Real.rpow_def_of_pos hnR, div_eq_inv_mul]
      congr 2
      dsimp [a]
      field_simp [(Real.log_neg hm0 hm1).ne]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (Nat.sub_one_lt_floor _).le
  have hb : q ≤ m⁻¹ * (n : ℝ) ^ (-C) :=
    (by rw [← hm]; exact (htail b).2 : q ≤ m ^ b).trans hpow
  calc
    _ ≤ (n : ℝ) ^ r * (q / M) :=
      mul_le_mul_of_nonneg_left hcond (Real.rpow_nonneg hnR.le _)
    _ ≤ (n : ℝ) ^ r * ((m⁻¹ * (n : ℝ) ^ (-C)) / (n : ℝ) ^ (-θ - 3)) := by
      gcongr
    _ = _ := by
      rw [mul_div_assoc, mul_left_comm, ← Real.rpow_sub hnR, ← Real.rpow_add hnR]
      congr 2
      ring

end BGW.LocallyFinite.NongenericHeight
