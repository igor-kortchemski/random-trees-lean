/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxForest
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The growing-prefix probability of a fixed number of logarithmically tall branches. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Local discrete measurable structure for optional finite-tree branches. -/
local instance : MeasurableSpace (Option PlaneTree) := ⊤
local instance : MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}

lemma measureReal_le_add_tv {E : Type*} [MeasurableSpace E]
    (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set E) (hA : MeasurableSet A) : P.real A ≤ Q.real A + tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  linarith [le_abs_self (P.real A - Q.real A)]

lemma iid_tallSlots_tendsto (h : IsNongenericLaw μ θ L) {γ m : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) (hγ : 0 < γ) (q : ℕ) (hq : 0 < q) :
    Tendsto (fun n : ℕ => (iidAttachedTreeLaw μ (attachedForestCutoff γ (1 / 2) n)).real
      (tallSlots (attachedForestCutoff γ (1 / 2) n) q
        ⌈Real.log n / (2 * -Real.log m)⌉₊)ᶜ) atTop (𝓝 0) := by
  have hm0 : 0 < m := hm ▸ h.mean_pos
  have hm1 : m < 1 := hm ▸ h.mean_lt_one
  have hlog : 0 < -Real.log m := neg_pos.mpr (Real.log_neg hm0 hm1)
  obtain ⟨c, hc, htail⟩ := heightTail_geometric h
  let a := γ / (4 * q)
  have ha : 0 < a := by dsimp [a]; positivity
  let B (n : ℕ) := ⌊a * (n : ℝ)⌋₊
  let b (n : ℕ) := ⌈Real.log n / (2 * -Real.log m)⌉₊
  have hB (n : ℕ) : B n * q ≤ attachedForestCutoff γ (1 / 2) n := by
    apply Nat.le_floor
    push_cast
    have hf := Nat.floor_le (show 0 ≤ a * (n : ℝ) by positivity)
    calc
      (B n : ℝ) * q ≤ a * n * q := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = γ * (n : ℝ) / 4 := by
        dsimp [a]
        field_simp
      _ ≤ γ * (1 / 2) * n := by nlinarith [mul_nonneg hγ.le (Nat.cast_nonneg n)]
  have hBge : ∀ᶠ n : ℕ in atTop, a / 2 * (n : ℝ) ≤ B n := by
    have hlin : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ha
    filter_upwards [hlin.eventually_ge_atTop 2] with n hn
    have hf := Nat.sub_one_lt_floor (a * (n : ℝ))
    change a * (n : ℝ) - 1 < (B n : ℝ) at hf
    linarith
  have hpower : ∀ᶠ n : ℕ in atTop,
      m * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ m ^ b n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb := Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg hn1) (by positivity : 0 ≤ 2 * -Real.log m))
    have he : m ^ (Real.log n / (2 * -Real.log m)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hm0, Real.rpow_def_of_pos hnR]
      congr 1
      field_simp [(Real.log_neg hm0 hm1).ne]
    have hone : m * m ^ (Real.log n / (2 * -Real.log m)) =
        m ^ (1 + Real.log n / (2 * -Real.log m)) := by
      rw [Real.rpow_add hm0, Real.rpow_one]
    rw [← Real.rpow_natCast, ← he, hone]
    exact Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (by simpa [b, add_comm] using hb.le)
  have hprod : Tendsto (fun n : ℕ => (B n : ℝ) * (heightTail μ (b n)).toReal) atTop atTop := by
    have hg : Tendsto (fun n : ℕ => (a / 2 * (c * m)) * (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    apply tendsto_atTop_mono' _ _ hg
    filter_upwards [hBge, hpower, eventually_ge_atTop (1 : ℕ)] with n hnB hnp hn1
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsurv : c * (m * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (heightTail μ (b n)).toReal :=
      (mul_le_mul_of_nonneg_left hnp hc.le).trans (by rw [← hm]; exact (htail (b n)).1)
    calc
      _ = (a / 2 * n) * (c * (m * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
        have he : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
          calc
            _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hnR]; norm_num
        linear_combination -(a / 2 * (c * m)) * he
      _ ≤ (B n : ℝ) * (heightTail μ (b n)).toReal :=
        mul_le_mul hnB hsurv (by positivity) (by positivity)
  apply squeeze_zero (g := fun n => (q : ℝ) *
    Real.exp (-((B n : ℝ) * (heightTail μ (b n)).toReal))) (fun _ => measureReal_nonneg)
  · exact fun n => iid_tallSlots_compl_bound h _ _ _ _ (hB n)
  · simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)).const_mul
      (q : ℝ)

end

end BGW.LocallyFinite.NongenericHeight
