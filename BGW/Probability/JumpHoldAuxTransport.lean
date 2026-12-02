/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.JumpHoldAuxWindow
import all BGW.Probability.JumpHoldAuxSigned
import all BGW.Probability.JumpHoldAuxChain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Transport of compensation to the path law
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BGW.Probability.JumpHold

private theorem cemeteryRate_measurable_finite
    {q : WithTop ℝ → ℝ≥0∞} (hq : Measurable q)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C) :
    let ρ (z : WithTop ℝ) := if z = ⊤ then 0 else q z
    Measurable ρ ∧ ∀ z, ρ z ≠ ⊤ := by
  dsimp only
  refine ⟨measurable_const.piecewise (measurableSet_singleton ⊤) hq, ?_⟩
  intro z
  induction z using WithTop.recTopCoe with
  | top => simp
  | coe y =>
    obtain ⟨C, hC⟩ := hbounded y
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (by simpa using hC y le_rfl)

open scoped Classical in
private theorem markedHoldingJump_Ioc {E : Type*} (q : E → ℝ≥0∞)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (D : Set (HoldingSource E))
    (g : E × E → ℝ) (n : ℕ) (w : HoldingSource E) :
    markedHoldingJump q (Ioc s u) D g n w =
      if w ∈ D then
        (if holdingTimes q w (n + 1) ≤ ENNReal.ofReal u then g (w.1 n, w.1 (n + 1)) else 0) -
        (if holdingTimes q w (n + 1) ≤ ENNReal.ofReal s then g (w.1 n, w.1 (n + 1)) else 0)
      else 0 := by
  classical
  let j := holdingTimes q w (n + 1)
  simp only [markedHoldingJump, ← show j = holdingTimes q w (n + 1) from rfl]
  by_cases hd : w ∈ D
  · by_cases hj : j = ⊤
    · simp [hd, hj]
    · simp only [hd, hj, ne_eq, not_false_eq_true, true_and, mem_Ioc, ite_true,
        ← ENNReal.ofReal_lt_iff_lt_toReal hs hj,
        ← ENNReal.le_ofReal_iff_toReal_le hj (hs.trans hsu)]
      by_cases hu : j ≤ ENNReal.ofReal u
      · by_cases hsj : j ≤ ENNReal.ofReal s <;> simp [hu, hsj, lt_iff_not_ge]
      · have hsj : ¬ j ≤ ENNReal.ofReal s :=
          fun hj' => hu (hj'.trans (ENNReal.ofReal_le_ofReal hsu))
        simp [hu, hsj]
  · simp [hd]

private theorem ae_holdingTimes_cemeteryRate
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [IsMarkovKernel κ] (x : ℝ)
    (hfinite : ∀ y : ℝ, κ (y : WithTop ℝ) {⊤} = 0) (q : WithTop ℝ → ℝ≥0∞) :
    ∀ᵐ w ∂holdingSourceLaw κ (x : WithTop ℝ),
      holdingTimes (fun z => if z = ⊤ then 0 else q z) w = holdingTimes q w := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have (n : ℕ) : IsMarkovKernel (lastStateKernel κ n) := by
    unfold lastStateKernel
    infer_instance
  have hchain :
      ∀ᵐ z ∂Kernel.trajMeasure (X := fun _ : ℕ => WithTop ℝ)
        (Measure.dirac (x : WithTop ℝ)) (lastStateKernel κ), ∀ n, z n ∈ Iio ⊤ := by
    apply ae_all_chainStates κ (x : WithTop ℝ) measurableSet_Iio (WithTop.coe_lt_top x)
    intro z hz
    obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (mem_Iio.mp hz))
    have he : Iio (⊤ : WithTop ℝ) = ({⊤} : Set (WithTop ℝ))ᶜ := by
      ext u
      change u < ⊤ ↔ u ≠ ⊤
      exact lt_top_iff_ne_top
    exact mem_ae_iff.mpr (by simpa [he] using hfinite y)
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (ν := Measure.infinitePi fun _ : ℕ => expMeasure 1)).ae hchain] with w hw
  funext n
  apply Finset.sum_congr rfl
  intro i _
  simp [ne_of_lt (mem_Iio.mp (hw i))]

private theorem integrable_holdingIncrement
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [IsMarkovKernel κ] (x : ℝ)
    (q : WithTop ℝ → ℝ≥0∞) (hq : Measurable q)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C)
    {v : WithTop ℝ → ℝ} (hvtop : v ⊤ = 0)
    {b K : ℝ} (hv : ∀ y : ℝ, ‖v (y : WithTop ℝ)‖ ≤ K)
    (hsupp : ∀ y : ℝ, b < y → v (y : WithTop ℝ) = 0)
    {u : ℝ} (hu : 0 ≤ u) {I : Set ℝ} (hI : I ⊆ Icc 0 u) (D : Set (HoldingSource (WithTop ℝ))) :
    let ρ (z : WithTop ℝ) := if z = ⊤ then 0 else q z
    (∫⁻ w, ∑' n, markedHoldingJump ρ I D (fun p => ‖v p.2 - v p.1‖ₑ) n w
      ∂holdingSourceLaw κ (x : WithTop ℝ)) < ⊤ := by
  dsimp only
  let ρ (z : WithTop ℝ) := if z = ⊤ then 0 else q z
  obtain ⟨hρ, hρfin⟩ := cemeteryRate_measurable_finite hq hbounded
  obtain ⟨C, hC⟩ := hbounded b
  let V (z : WithTop ℝ) : ℝ≥0∞ := (Iic (b : WithTop ℝ)).indicator (fun _ => 1) z
  have hV : Measurable V := measurable_const.indicator measurableSet_Iic
  have hv₁ (z : WithTop ℝ) : V z ≤ 1 := by
    by_cases hz : z ∈ Iic (b : WithTop ℝ) <;> simp [V, hz]
  have hcap (z : WithTop ℝ) : ρ z * V z ≤ C := by
    induction z using WithTop.recTopCoe with
    | top => simp [ρ]
    | coe y =>
      by_cases hy : y ≤ b
      · simpa [V, ρ, hy] using hC y hy
      · simp [V, hy]
  have hvK (z : WithTop ℝ) : ‖v z‖ₑ ≤ (Real.toNNReal K : ℝ≥0∞) * V z := by
    induction z using WithTop.recTopCoe with
    | top => simp [hvtop]
    | coe y =>
      by_cases hy : y ≤ b
      · simpa [V, hy, ← ofReal_norm, ENNReal.ofReal] using ENNReal.ofReal_le_ofReal (hv y)
      · simp [V, hy, hsupp y (lt_of_not_ge hy)]
  apply lintegral_absMarks_lt_top κ (x : WithTop ℝ) ⊤ ρ hρ hρfin (by simp [ρ])
    hu hI D hV hv₁ hcap
  intro z y
  rw [mul_add]
  exact enorm_sub_le.trans (add_le_add (hvK y) (hvK z) |>.trans_eq (add_comm _ _))

private theorem setIntegral_balance_of_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u)
    {H : ℝ × Ω → ℝ}
    (hH : Integrable H ((volume.restrict (Icc 0 u)).prod μ))
    {v₀ v₁ v₂ : Ω → ℝ}
    (h₁ : Integrable v₁ μ) (h₂ : Integrable v₂ μ)
    {A : Set Ω}
    (h₀ : IntegrableOn (fun p => v₁ p - v₀ p - ∫ t in Icc 0 s, H (t, p)) A μ)
    (hbalance : (∫ p in A, v₂ p - v₁ p ∂μ) =
      ∫ p in A, (∫ t in Ioc s u, H (t, p)) ∂μ) :
    (∫ p in A, v₂ p - v₀ p - (∫ t in Icc 0 u, H (t, p)) ∂μ) =
      ∫ p in A, v₁ p - v₀ p - (∫ t in Icc 0 s, H (t, p)) ∂μ := by
  have hsplit : ∀ᵐ p ∂μ, (∫ t in Icc 0 u, H (t, p)) =
      (∫ t in Icc 0 s, H (t, p)) + ∫ t in Ioc s u, H (t, p) := by
    filter_upwards [hH.prod_left_ae] with p hp
    change IntegrableOn (fun t => H (t, p)) (Icc 0 u) at hp
    rw [← Icc_union_Ioc_eq_Icc hs hsu]
    refine setIntegral_union (Set.disjoint_left.mpr fun t h₁t h₂t =>
      h₂t.1.not_ge h₁t.2) measurableSet_Ioc
      (hp.mono_set (Icc_subset_Icc_right hsu)) ?_
    exact hp.mono_set (fun _ ht => ⟨hs.trans ht.1.le, ht.2⟩)
  have hL (t : Set ℝ) (ht : t ⊆ Icc 0 u) : Integrable (fun p => ∫ r in t, H (r, p)) μ := by
    have hi := hH.mono_measure (Measure.prod_mono (Measure.restrict_mono ht le_rfl) le_rfl)
    exact hi.integral_prod_right
  have hw := hL (Ioc s u) (fun _ ht => ⟨hs.trans ht.1.le, ht.2⟩)
  let C₁ (p : Ω) := v₁ p - v₀ p - ∫ t in Icc 0 s, H (t, p)
  have he : (fun p => v₂ p - v₀ p - (∫ t in Icc 0 u, H (t, p))) =ᵐ[μ.restrict A]
      fun p => C₁ p + ((v₂ p - v₁ p) - ∫ t in Ioc s u, H (t, p)) := by
    filter_upwards [ae_mono Measure.restrict_le_self hsplit] with p hp
    simp only [C₁, hp]
    ring
  have hi : IntegrableOn (fun p => (v₂ p - v₁ p) - ∫ t in Ioc s u, H (t, p)) A μ :=
    ((h₂.sub h₁).sub hw).integrableOn
  have h₀' : IntegrableOn C₁ A μ := h₀
  rw [integral_congr_ae he, integral_add h₀' hi]
  have hd := integral_sub (show IntegrableOn (fun p => v₂ p - v₁ p) A μ from
    (h₂.sub h₁).integrableOn) hw.integrableOn
  rw [hd, hbalance, sub_self, add_zero]

end BGW.Probability.JumpHold
