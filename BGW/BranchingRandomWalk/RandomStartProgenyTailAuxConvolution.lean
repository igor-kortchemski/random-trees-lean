/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Heavy-tail convolution helpers for random-start progeny
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.RandomStartProgenyTail

private def weight (n : ℕ) : ℝ := n * Real.log n ^ 2

private theorem weight_top : Tendsto weight atTop atTop := by
  apply tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' _ ((hlog.eventually_ge_atTop 1).mono
    fun _ hx => le_self_pow₀ hx (by norm_num : 2 ≠ 0)) hlog

private theorem weight_eventually_pos : ∀ᶠ n in atTop, 0 < weight n :=
  weight_top.eventually_gt_atTop 0

private theorem log_const_mul_equivalent {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ => Real.log (c * n)) ~[atTop] (fun n : ℕ => Real.log n) := by
  have htop : Tendsto (fun n : ℕ => ‖Real.log (n : ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (IsEquivalent.refl (u := fun n : ℕ => Real.log (n : ℝ))
    (l := atTop)).add_const_of_norm_tendsto_atTop htop (c := Real.log c)
  apply h.congr'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.sub_apply]
    rw [Real.log_mul hc.ne' (show (n : ℝ) ≠ 0 by
      exact_mod_cast (Nat.ne_of_gt hn))]
    ring
  · exact EventuallyEq.rfl

private theorem weight_equivalent {q : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hq : (fun n : ℕ => (q n : ℝ)) ~[atTop] (fun n : ℕ => c * n)) :
    Tendsto (fun n : ℕ => weight (q n) / weight n) atTop (𝓝 c) := by
  have hc_top : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hlog := (hq.log hc_top).trans (log_const_mul_equivalent hc)
  have hw := hq.mul (hlog.pow 2)
  have hw' : Tendsto (fun n => weight (q n) / (c * weight n)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one (v := fun n : ℕ => c * weight n) ?_).mp
    · convert hw using 1 <;> ext n <;> simp [weight, mul_assoc]
    · filter_upwards [weight_eventually_pos] with n hn
      positivity
  have hmul := hw'.const_mul c
  have heq : (fun n => c * (weight (q n) / (c * weight n))) =ᶠ[atTop]
      (fun n => weight (q n) / weight n) := by
    filter_upwards [weight_eventually_pos] with n hn
    field_simp [hc.ne', hn.ne']
  simpa only [mul_one] using hmul.congr' heq

private theorem tendsto_tail_zero_of_normalized
    (μ : Measure ℝ≥0∞) {κ : ℝ}
    (htail : Tendsto (fun n : ℕ => weight n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => (μ {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (weight n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp weight_top
  have hprod := htail.mul hinv
  have hprod' : Tendsto (fun n => (weight n * (μ {z | (n : ℝ≥0∞) < z}).toReal) *
      (weight n)⁻¹) atTop (𝓝 0) := by simpa using hprod
  refine Tendsto.congr' ?_ hprod'
  filter_upwards [weight_eventually_pos] with n hn
  field_simp [hn.ne']

private theorem tendsto_weight_mul_tail_rescaled {q : ℕ → ℕ} {c κ : ℝ}
    (μ : Measure ℝ≥0∞) (hc : 0 < c)
    (hq : (fun n : ℕ => (q n : ℝ)) ~[atTop] (fun n : ℕ => c * n))
    (hqtop : Tendsto q atTop atTop)
    (htail : Tendsto (fun n : ℕ => weight n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => weight n * (μ {z | (q n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 (c⁻¹ * κ)) := by
  have hratio := weight_equivalent hc hq
  have hscaled := (htail.comp hqtop)
  have hinv := hratio.inv₀ hc.ne'
  have hprod := hinv.mul hscaled
  simp only [Function.comp_def] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [(hqtop.eventually weight_eventually_pos), weight_eventually_pos] with n hqn hn
  field_simp [hqn.ne', hn.ne']

private theorem tendsto_weight_mul_tail_mul_tail_rescaled {q : ℕ → ℕ} {c κ₁ κ₂ : ℝ}
    (μ ν : Measure ℝ≥0∞) (hc : 0 < c)
    (hq : (fun n : ℕ => (q n : ℝ)) ~[atTop] (fun n : ℕ => c * n))
    (hqtop : Tendsto q atTop atTop)
    (h₁ : Tendsto (fun n : ℕ => weight n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n : ℕ => weight n * (ν {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ₂)) :
    Tendsto (fun n : ℕ => weight n * ((μ {z | (q n : ℝ≥0∞) < z}).toReal *
      (ν {z | (q n : ℝ≥0∞) < z}).toReal)) atTop (𝓝 0) := by
  have hratio := weight_equivalent hc hq
  have hscaled := h₁.comp hqtop
  simp only [Function.comp_def] at hscaled
  have hzero := (tendsto_tail_zero_of_normalized ν h₂).comp hqtop
  have hlim := ((hratio.inv₀ hc.ne').mul hscaled).mul hzero
  simp only [Function.comp_def, inv_div] at hlim
  have heq : (fun n => (weight n / weight (q n)) *
      (weight (q n) * (μ {z | (q n : ℝ≥0∞) < z}).toReal) *
        (ν {z | (q n : ℝ≥0∞) < z}).toReal) =ᶠ[atTop]
      (fun n => weight n * ((μ {z | (q n : ℝ≥0∞) < z}).toReal *
        (ν {z | (q n : ℝ≥0∞) < z}).toReal)) := by
    filter_upwards [(hqtop.eventually weight_eventually_pos), weight_eventually_pos] with n hqn hn
    field_simp [hqn.ne', hn.ne']
  have hfinal := hlim.congr' heq
  simpa only [mul_zero] using hfinal

private theorem tendsto_weight_mul_add_const_tail (a : ℕ) (μ : Measure ℝ≥0∞) {κ : ℝ}
    (htail : Tendsto (fun n : ℕ => weight n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => weight n *
      (μ {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + z}).toReal) atTop (𝓝 κ) := by
  have hratio : Tendsto (fun n : ℕ => ((n - a : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => 1 - (a : ℝ) / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply Tendsto.congr' ?_ hlim
    filter_upwards [eventually_ge_atTop (a + 1)] with n hn
    have ha : a ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Nat.cast_sub ha]
    field_simp
  have hq : (fun n : ℕ => ((n - a : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (1 : ℝ) * n) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    change Tendsto (fun n : ℕ => ((n - a : ℕ) : ℝ) / (1 * (n : ℝ))) atTop (𝓝 1)
    simpa only [one_mul] using hratio
  have hshift := tendsto_weight_mul_tail_rescaled μ zero_lt_one hq
    (tendsto_sub_atTop_nat a) htail
  apply Tendsto.congr' ?_ (by simpa using hshift)
  filter_upwards [eventually_ge_atTop a] with n hn
  have hset : {z : ℝ≥0∞ | (n : ℝ≥0∞) - (a : ℝ≥0∞) < z} =
      {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + z} := by
    have hrep : (n : ℝ≥0∞) - (a : ℝ≥0∞) + (a : ℝ≥0∞) = n := by
      rw [tsub_add_cancel_of_le]
      exact_mod_cast hn
    ext z
    change (n : ℝ≥0∞) - (a : ℝ≥0∞) < z ↔ (n : ℝ≥0∞) < (a : ℝ≥0∞) + z
    constructor
    · intro h
      have h' : (n : ℝ≥0∞) - (a : ℝ≥0∞) + a < z + a :=
        (ENNReal.add_lt_add_iff_right (ENNReal.natCast_ne_top a)).mpr h
      rw [hrep] at h'
      simpa [add_comm] using h'
    · intro h
      apply (ENNReal.add_lt_add_iff_right (ENNReal.natCast_ne_top a)).mp
      rw [hrep]
      simpa [add_comm] using h
  rw [hset]

private theorem floor_linear_equivalent {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ)) ~[atTop] (fun n : ℕ => c * n) := by
  have htop : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  exact Asymptotics.isEquivalent_nat_floor.comp_tendsto htop

private theorem tendsto_natFloor_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)


private theorem nat_sub_equivalent (a : ℕ) :
    (fun n : ℕ => ((n - a : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ => 1 - (a : ℝ) / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop (a + 1)] with n hn
  have ha : a ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change 1 - (a : ℝ) / n = ((n - a : ℕ) : ℝ) / n
  rw [Nat.cast_sub ha]
  field_simp

private theorem weight_ratio_sub_div (a K : ℕ) (hK : 0 < K) :
    Tendsto (fun n : ℕ => weight n / weight ((n - a) / K)) atTop (𝓝 (K : ℝ)) := by
  let c : ℝ := 1 / K
  have hc : 0 < c := by dsimp [c]; positivity
  have hsub := nat_sub_equivalent a
  have hq : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ => c * n) := by
    have hfloor : (fun n : ℕ => (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ)) ~[atTop]
        (fun n : ℕ => c * ((n - a : ℕ) : ℝ)) :=
      (floor_linear_equivalent hc).comp_tendsto (tendsto_sub_atTop_nat a)
    have heq : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ)) := by
      filter_upwards with n
      rw [show c * ((n - a : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) / K by dsimp [c]; ring]
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have hfloor' : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) ~[atTop]
        (fun n : ℕ => c * ((n - a : ℕ) : ℝ)) := by
      apply hfloor.congr'
      · filter_upwards [heq] with n hn
        change (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ) - c * ((n - a : ℕ) : ℝ) =
          (((n - a) / K : ℕ) : ℝ) - c * ((n - a : ℕ) : ℝ)
        rw [hn]
      · exact EventuallyEq.rfl
    exact hfloor'.trans ((IsEquivalent.refl (u := fun _ : ℕ => c)).mul hsub)
  have hw := weight_equivalent hc hq
  have hi := hw.inv₀ hc.ne'
  simpa only [c, inv_div, one_div, inv_inv] using hi

private theorem exists_weight_ratio_sub_div_bound (a K : ℕ) (hK : 0 < K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, weight n / weight ((n - a) / K) ≤ D := by
  obtain ⟨D, hD⟩ := (weight_ratio_sub_div a K hK).bddAbove_range
  have hnonneg (n : ℕ) : 0 ≤ weight n / weight ((n - a) / K) := by
    apply div_nonneg <;> dsimp [weight] <;> positivity
  exact ⟨D, (hnonneg 0).trans (hD ⟨0, rfl⟩), fun n => hD ⟨n, rfl⟩⟩

private theorem tendsto_tail_zero_of_finite (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ]
    (hfin : ∀ᵐ z ∂μ, z ≠ ⊤) :
    Tendsto (fun n : ℕ => (μ {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 0) := by
  let s : ℕ → Set ℝ≥0∞ := fun n => {z | (n : ℝ≥0∞) < z}
  have hs (n : ℕ) : NullMeasurableSet (s n) μ :=
    (measurableSet_lt measurable_const measurable_id).nullMeasurableSet
  have hanti : Antitone s := by
    intro m n hmn z hz
    change (n : ℝ≥0∞) < z at hz
    change (m : ℝ≥0∞) < z
    exact lt_of_le_of_lt (by exact_mod_cast hmn) hz
  have hinter : (⋂ n, s n) = {z | ¬z ≠ ⊤} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_not]
    constructor
    · intro hz
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      exact (lt_asymm hn) (hz n)
    · intro hz n
      rw [hz]
      exact ENNReal.natCast_lt_top n
  have hm := tendsto_measure_iInter_atTop hs hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter, ae_iff.mp hfin] at hm
  have hr := ENNReal.tendsto_toReal ENNReal.zero_ne_top
  exact hr.comp hm

private theorem ae_pi_ne_top {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)]
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) :
    ∀ᵐ z ∂Measure.pi μ, (∑ i, z i) ≠ ⊤ := by
  have hi (i : ι) : ∀ᵐ z ∂Measure.pi μ, z i ≠ ⊤ :=
    (Measure.quasiMeasurePreserving_eval μ i).ae (hfin i)
  filter_upwards [ae_all_iff.mpr hi] with z hz
  exact ENNReal.sum_ne_top.mpr (fun i _ => hz i)

end BGW.BranchingRandomWalk.RandomStartProgenyTail
