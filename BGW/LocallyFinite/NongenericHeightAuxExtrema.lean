/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxTall
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The upper and lower events of the centered maximum of the iid prefix. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter BGW.PlaneTree
open scoped Topology

noncomputable section

/-- Local discrete measurable structure for finite-tree extrema. -/
local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
/-- Local discrete measurable structure for optional finite-tree extrema. -/
local instance : MeasurableSpace (Option PlaneTree) := ⊤
local instance : MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}

private lemma iid_tallSlots_one_le (h : IsNongenericLaw μ θ L) (k b : ℕ) :
    (iidAttachedTreeLaw μ k).real (tallSlots k 1 b) ≤ (k : ℝ) * (heightTail μ b).toReal := by
  classical
  let _ := finite_law_probability h
  let P : Measure (Fin k → PlaneTree) := Measure.pi fun _ => finiteBienaymeTreeLaw μ
  let F (i : Fin k) : Set (Fin k → PlaneTree) := {x | b ≤ (x i).treeHeight}
  have hsub : presentAttachedTreePrefix ⁻¹' tallSlots k 1 b ⊆ ⋃ i, F i := by
    rintro x ⟨slot, s, hs⟩
    refine Set.mem_iUnion.mpr ⟨slot 0, ?_⟩
    have he : x (slot 0) = s 0 := Option.some.inj (hs 0).1
    change b ≤ (x (slot 0)).treeHeight
    rw [he]
    exact (hs 0).2
  rw [iidAttachedTreeLaw, map_measureReal_apply (measurable_of_countable _)
    MeasurableSet.of_discrete]
  calc
    _ ≤ P.real (⋃ i, F i) := measureReal_mono hsub
    _ ≤ ∑ i, P.real (F i) := measureReal_iUnion_fintype_le F
    _ = _ := by
      have hF (i : Fin k) : P.real (F i) = (heightTail μ b).toReal := by
        let A : Set PlaneTree := {t | t.treeHeight < b}
        have he : F i = (fun x : Fin k → PlaneTree => x i) ⁻¹' Aᶜ := by
          ext x
          simp [F, A]
        rw [he, ← map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete]
        rw [(measurePreserving_eval (fun _ : Fin k => finiteBienaymeTreeLaw μ) i).map_eq,
          probReal_compl_eq_one_sub MeasurableSet.of_discrete]
        rw [show (finiteBienaymeTreeLaw μ).real A = _ from finite_law_height_lt h b]
        ring
      simp [hF]

lemma log_center_tendsto {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Tendsto (fun n : ℕ => Real.log n / -Real.log m) atTop atTop := by
  have hd := neg_pos.mpr (Real.log_neg hm0 hm1)
  simpa only [Function.comp_apply, div_eq_inv_mul] using
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (inv_pos.mpr hd)

private lemma log_center_power {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {n : ℕ} (hn : 0 < n) :
    m ^ (Real.log n / -Real.log m) = (n : ℝ)⁻¹ := by
  rw [Real.rpow_def_of_pos hm0]
  have hl := (Real.log_neg hm0 hm1).ne
  rw [show Real.log m * (Real.log n / -Real.log m) = -Real.log n by
    field_simp [hl], Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hn)]

lemma eventually_iid_upper_height (h : IsNongenericLaw μ θ L) {m γ η ε : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hγη : γ * η ≤ 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop,
      (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)).real
        (tallSlots (attachedForestCutoff γ η n) 1 ⌈Real.log n / -Real.log m + R⌉₊)
        ≤ ε := by
  have hm0 := hm ▸ h.mean_pos
  have hm1 := hm ▸ h.mean_lt_one
  obtain ⟨_, _, htail⟩ := heightTail_geometric h
  have hr : Tendsto (fun R : ℝ => m ^ R) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (Real.log_neg hm0 hm1)).2 tendsto_id)).congr ?_
    intro R
    exact (Real.rpow_def_of_pos hm0 R).symm
  obtain ⟨R, hR, hR0⟩ :=
    ((hr.eventually_le_const hε).and (eventually_ge_atTop 0)).exists
  refine ⟨R, hR0, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let a := Real.log n / -Real.log m
  let b := ⌈a + R⌉₊
  let k := attachedForestCutoff γ η n
  have hk : (k : ℝ) ≤ n := by
    have hu := Nat.floor_le (show 0 ≤ γ * η * (n : ℝ) by positivity)
    exact hu.trans (by simpa using mul_le_mul_of_nonneg_right hγη (Nat.cast_nonneg n))
  have hpow : m ^ b ≤ (n : ℝ)⁻¹ * m ^ R := by
    rw [← log_center_power hm0 hm1 hn, ← Real.rpow_add hm0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (Nat.le_ceil (a + R))
  calc
    _ ≤ (k : ℝ) * (heightTail μ b).toReal := iid_tallSlots_one_le h k b
    _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * m ^ R) :=
      mul_le_mul hk ((by rw [← hm]; exact (htail b).2 : _ ≤ m ^ b).trans hpow)
        ENNReal.toReal_nonneg (Nat.cast_nonneg n)
    _ = m ^ R := by rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    _ ≤ ε := hR

lemma eventually_iid_lower_height (h : IsNongenericLaw μ θ L) {m γ ε : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop,
      (iidAttachedTreeLaw μ (attachedForestCutoff γ (1 / 2) n)).real
        (tallSlots (attachedForestCutoff γ (1 / 2) n) 1 ⌈Real.log n / -Real.log m - R⌉₊)ᶜ
          ≤ ε := by
  have hm0 := hm ▸ h.mean_pos
  have hm1 := hm ▸ h.mean_lt_one
  have hd := neg_pos.mpr (Real.log_neg hm0 hm1)
  obtain ⟨c, hc, htail⟩ := heightTail_geometric h
  let C : ℝ := γ / 4 * (c * m)
  have hC : 0 < C := by dsimp [C]; positivity
  have hRtop : Tendsto (fun R : ℝ => m ^ (-R)) atTop atTop := by
    simp only [Real.rpow_def_of_pos hm0, mul_neg, ← neg_mul]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)
  have hr := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hRtop.const_mul_atTop hC))
  obtain ⟨R, hR, hR0⟩ :=
    ((hr.eventually_le_const hε).and (eventually_ge_atTop 0)).exists
  refine ⟨R, hR0, ?_⟩
  have hkn : Tendsto (fun n : ℕ => γ * (1 / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (log_center_tendsto hm0 hm1).eventually_ge_atTop R, hkn.eventually_ge_atTop 2] with n hn ha hk
  let a := Real.log n / -Real.log m
  let b := ⌈a - R⌉₊
  let k := attachedForestCutoff γ (1 / 2) n
  have hk' : γ / 4 * (n : ℝ) ≤ (k : ℝ) := by
    have := Nat.sub_one_lt_floor (γ * (1 / 2) * (n : ℝ))
    change γ * (1 / 2) * (n : ℝ) - 1 < (k : ℝ) at this
    linarith
  have hpow : (n : ℝ)⁻¹ * (m * m ^ (-R)) ≤ m ^ b := by
    rw [← log_center_power hm0 hm1 hn]
    have he : m * m ^ (-R) = m ^ (1 + -R) := by rw [Real.rpow_add hm0, Real.rpow_one]
    rw [he, ← Real.rpow_add hm0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le
    have hb := Nat.ceil_lt_add_one (sub_nonneg.mpr ha)
    change (b : ℝ) < a - R + 1 at hb
    change (b : ℝ) ≤ a + (1 + -R)
    linarith
  have hprod : C * m ^ (-R) ≤ (k : ℝ) * (heightTail μ b).toReal := by
    have hz : c * ((n : ℝ)⁻¹ * (m * m ^ (-R))) ≤ (heightTail μ b).toReal :=
      (mul_le_mul_of_nonneg_left hpow hc.le).trans (by rw [← hm]; exact (htail b).1)
    have hh := mul_le_mul hk' hz (by positivity) (Nat.cast_nonneg k)
    convert hh using 1
    dsimp [C]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  calc
    _ ≤ (1 : ℝ) * Real.exp (-((k : ℝ) * (heightTail μ b).toReal)) := by
      simpa only [Nat.cast_one] using iid_tallSlots_compl_bound h k 1 k b (by simp)
    _ ≤ ε := by
      rw [one_mul]
      exact (Real.exp_le_exp.mpr (neg_le_neg hprod)).trans hR

end

end BGW.LocallyFinite.NongenericHeight
