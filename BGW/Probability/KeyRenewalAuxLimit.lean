/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Cauchy
import all BGW.Probability.KeyRenewalAuxHarmonic

/-! # Translated limits of the smoothed renewal equation -/

open Filter Set MeasureTheory Topology
open scoped MeasureTheory NNReal

namespace BGW.Probability.KeyRenewalAuxLimit

private theorem exists_pointwise_subsequence (F : ℕ → ℝ → ℝ) (C : ℝ) {K : ℝ≥0}
    (hb : ∀ n x, |F n x| ≤ C) (hK : ∀ n, LipschitzWith K (F n)) :
    ∃ (g : ℝ → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ LipschitzWith K g ∧
      (∀ x, |g x| ≤ C) ∧ ∀ x, Tendsto (fun n => F (σ n) x) atTop (𝓝 (g x)) := by
  let q : ℕ → ℚ → ℝ := fun n a => F n a
  let S : Set (ℚ → ℝ) := {f | ∀ a, f a ∈ Icc (-C) C}
  have hS : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨q', _, σ, hσ, hq⟩ := hS.tendsto_subseq (x := q) fun n a =>
    abs_le.mp (hb n a)
  have hqr (a : ℚ) : Tendsto (fun n => F (σ n) (a : ℝ)) atTop (𝓝 (q' a)) :=
    tendsto_pi_nhds.mp hq a
  have hc (x : ℝ) : CauchySeq (fun n => F (σ n) x) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    let R : ℝ := max 1 K
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    have hδ : 0 < ε / (3 * R) := by positivity
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast x (ε / (3 * R)) hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hqr a).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hclose (i : ℕ) : dist (F (σ i) x) (F (σ i) a) < ε / 3 := by
      calc
        _ ≤ (K : ℝ) * dist x a := (hK (σ i)).dist_le_mul x a
        _ ≤ R * dist x a := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
        _ < ε / 3 := by
          have hd : dist x (a : ℝ) < ε / (3 * R) := by simpa [dist_comm] using ha
          have h := mul_lt_mul_of_pos_left hd hR
          field_simp at h
          linarith
    calc
      _ ≤ dist (F (σ n) x) (F (σ n) a) +
          (dist (F (σ n) a) (F (σ m) a) + dist (F (σ m) a) (F (σ m) x)) :=
        (dist_triangle (F (σ n) x) (F (σ n) a) (F (σ m) x)).trans <|
          add_le_add (le_refl _) (dist_triangle (F (σ n) a) (F (σ m) a) (F (σ m) x))
      _ < ε := by
        have h₁ := hclose n
        have h₂ := hN n hn m hm
        have h₃ := hclose m
        rw [dist_comm (F (σ m) a)]
        linarith
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨g, σ, hσ, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_, hg⟩
  · exact le_of_tendsto ((hg x).dist (hg y)) (.of_forall fun n =>
      (hK (σ n)).dist_le_mul x y)
  · exact le_of_tendsto ((continuous_abs.tendsto _).comp (hg x))
      (.of_forall fun n => hb (σ n) x)

private theorem tendsto_of_smoothed_renewal_eq (ν ρ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsFiniteMeasure ρ] (hν : ν (Ioi 0)ᶜ = 0)
    (hn : ∀ h : ℝ, 0 < h → 0 < ν (range (fun n : ℕ => (n : ℝ) * h))ᶜ)
    (A e : ℝ → ℝ) (C : ℝ) {K : ℝ≥0} (hb : ∀ x, |A x| ≤ C) (hA : LipschitzWith K A)
    (he : Tendsto e atTop (𝓝 0)) (hr : ∀ x, A x = e x + ∫ y, A (x - y) ∂ν)
    (L : ℝ) (hnorm : ∀ᶠ t : ℝ in atTop, (∫ y, A (t - y) ∂ρ) = L)
    (hρ : 0 < ρ.real univ) : Tendsto A atTop (𝓝 (L / ρ.real univ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra! hbad
  have hseq (n : ℕ) : ∃ x : ℝ, n ≤ x ∧ ε ≤ dist (A x) (L / ρ.real univ) := by
    have h := hbad.and_eventually (eventually_ge_atTop (n : ℝ))
    obtain ⟨t, ht, hn⟩ := h.exists
    exact ⟨t, hn, ht⟩
  choose s hs using hseq
  have hs' : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact (eventually_ge_atTop n).mono fun m hm =>
      hn.le.trans ((Nat.cast_le.mpr hm).trans (hs m).1)
  obtain ⟨g, σ, hσ, hg, hgb, hconv⟩ := exists_pointwise_subsequence
    (fun n x => A (s n + x)) C (fun n x => hb _) (fun n => by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [Real.dist_eq, show s n + x - (s n + y) = x - y by ring] using
        hA.dist_le_mul (s n + x) (s n + y))
  have hsσ : Tendsto (fun n => s (σ n)) atTop atTop := hs'.comp hσ.tendsto_atTop
  have hAm : Measurable A := hA.continuous.measurable
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
      Tendsto (fun n => ∫ y, A (s (σ n) + x - y) ∂μ) atTop
        (𝓝 (∫ y, g (x - y) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun _ => (by fun_prop : Measurable fun y => A (s (σ _) + x - y))
        |>.aestronglyMeasurable)
      (.of_forall fun _ => ae_of_all _ fun _ => hb _) (integrable_const _) ?_
    refine ae_of_all _ fun y => ?_
    simpa only [add_sub_assoc] using hconv (x - y)
  have hgh (x : ℝ) : (∫ y, g (x - y) ∂ν) = g x := by
    have hshift : Tendsto (fun n => s (σ n) + x) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [tendsto_atTop.1 hsσ (b - x)] with n hn
      linarith
    have hh := (he.comp hshift).add (hi ν x)
    simp only [zero_add] at hh
    change Tendsto (fun n => e (s (σ n) + x) + ∫ y, A (s (σ n) + x - y) ∂ν) atTop
      (𝓝 (∫ y, g (x - y) ∂ν)) at hh
    simp_rw [← hr] at hh
    exact tendsto_nhds_unique hh (hconv x)
  have hconst := KeyRenewalAuxHarmonic.harmonic_constant ν hν hn g hg.continuous C hgb hgh
  have hρlim : Tendsto (fun n => ∫ y, A (s (σ n) - y) ∂ρ) atTop
      (𝓝 (ρ.real univ * g 0)) := by
    simpa only [add_zero, hconst, integral_const, smul_eq_mul] using hi ρ 0
  have heq : (fun n => ∫ y, A (s (σ n) - y) ∂ρ) =ᶠ[atTop] fun _ => L :=
    hsσ.eventually hnorm
  have hc : Tendsto (fun n => ∫ y, A (s (σ n) - y) ∂ρ) atTop (𝓝 L) :=
    tendsto_const_nhds.congr' heq.symm
  have hg0 : g 0 = L / ρ.real univ :=
    (eq_div_iff hρ.ne').2 (by rw [mul_comm]; exact tendsto_nhds_unique hρlim hc)
  have hlim : Tendsto (fun n => A (s (σ n))) atTop (𝓝 (L / ρ.real univ)) := by
    simpa only [add_zero, hg0] using hconv 0
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (not_lt_of_ge (hs (σ n)).2) hn

end BGW.Probability.KeyRenewalAuxLimit
