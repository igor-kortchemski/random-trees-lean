/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.LocalLimit
public import BGW.StableTrees.Scalar.ForestWalkBridge

/-! # Size probabilities on the admissible lattice

Kemperman's identity identifies the size probability with a walk probability.
The scalar local limit theorem gives its asymptotic constant and eventual
positivity on the admissible lattice.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace BGW.StableTrees.Attraction

open BGW.LocallyFinite (bienaymeLaw sizeEvent)

/-- Kemperman at `ℓ = 1`: `n P[ζ = n] = P[W_n = -1]` for `n ≥ 1`.
The positive-time premise `_hn` licenses division by `n` in the forest formula. -/
theorem nat_mul_sizeProb {μ : PMF ℕ} {n : ℕ} (_hn : 1 ≤ n) :
    (n : ℝ) * (bienaymeLaw μ.toMeasure).real (sizeEvent n) = walkProb μ n (-1) := by
  have hF : BGW.forestWeight μ 1 n = bienaymeLaw μ.toMeasure (sizeEvent n) := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      BGW.LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent μ.toMeasure n
  have hsize : (bienaymeLaw μ.toMeasure).real (sizeEvent n) =
      1 / (n : ℝ) * walkProb μ n (-1) := by
    simpa only [hF, ← measureReal_def, Nat.cast_one] using
      Scalar.forestWeight_toReal_eq μ (ℓ := 1) le_rfl _hn
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt _hn)
  rw [hsize, ← mul_assoc, mul_one_div_cancel hn, one_mul]

/-- The size law with its **exact** constant, on the admissible lattice
`d ∣ n - 1` (`d = latticeSpan μ`): `n a_n P[ζ = n] - d p₁(0) → 0`.
[Kortchemski2012], Lemma 1.11 (`lem:locallimit`) gives the aperiodic asymptotic, and
Remark 1.12 (`rem:lattice`) gives eventual lattice admissibility. The periodic factor `d`
comes from the lattice local limit theorem `Scalar.localLimit`. -/
theorem sizeProb_lattice_asymp {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Scalar.latticeSpan μ : ℤ) ∣ (n : ℤ) - 1) →
      |(n : ℝ) * a n * (bienaymeLaw μ.toMeasure).real (sizeEvent n) -
          Scalar.latticeSpan μ * Scalar.stableDensity α 0| ≤ ε := by
  set d : ℝ := (Scalar.latticeSpan μ : ℝ) with hd
  have harg : Tendsto (fun n : ℕ => (-1 : ℝ) / a n) atTop (𝓝 0) :=
    (Scalar.tendsto_atTop h).const_div_atTop (-1)
  have hden : Tendsto (fun n : ℕ => d * Scalar.stableDensity α ((-1 : ℝ) / a n)) atTop
      (𝓝 (d * Scalar.stableDensity α 0)) :=
    ((Scalar.continuous_stableDensity h.alpha_mem).continuousAt.tendsto.comp harg).const_mul _
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hden (ε / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Scalar.localLimit h (show 0 < ε / 2 by positivity)
  refine ⟨max (max N₀ N₁) 1, fun n hn hdvd => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1' : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hLL := hN₁ n hn1' (-1) (by rwa [show (-1 : ℤ) + n = n - 1 by ring])
  simp only [Int.cast_neg, Int.cast_one] at hLL
  have hcl := hN₀ n hn0
  rw [Real.dist_eq] at hcl
  have hE : (n : ℝ) * a n * (bienaymeLaw μ.toMeasure).real (sizeEvent n) =
      a n * walkProb μ n (-1) := by
    rw [← nat_mul_sizeProb (μ := μ) hn1]; ring
  rw [hE]
  calc _ ≤ |a n * walkProb μ n (-1) - d * Scalar.stableDensity α ((-1 : ℝ) / a n)| +
        |d * Scalar.stableDensity α ((-1 : ℝ) / a n) - d * Scalar.stableDensity α 0| :=
      abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hLL hcl.le
    _ = ε := by ring

/-- **Remark 1.12** (both halves, in terms of `d = latticeSpan μ`, the span of `supp μ`
since `μ 0 > 0`): for large `n`, `P[ζ = n] > 0` iff `d ∣ n - 1`.
See [Kortchemski2012], Remark 1.12 (`rem:lattice`). -/
theorem sizeProb_pos_iff {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 ↔
        (Scalar.latticeSpan μ : ℤ) ∣ (n : ℤ) - 1) := by
  have hd : (0 : ℝ) < Scalar.latticeSpan μ := by
    exact_mod_cast Scalar.latticeSpan_pos h.critical h.nondegenerate
  have hp0 := Scalar.stableDensity_zero_pos h.alpha_mem
  obtain ⟨N, hN⟩ := sizeProb_lattice_asymp h (show 0 < (Scalar.latticeSpan μ : ℝ) *
    Scalar.stableDensity α 0 / 2 by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  constructor
  · intro hne
    by_contra hnd
    apply hne
    have h0 : walkProb μ n (-1) = 0 :=
      Scalar.walkProb_eq_zero_of_not_dvd h (by rwa [show (-1 : ℤ) + n = n - 1 by ring])
    have := nat_mul_sizeProb (μ := μ) hn1
    rw [h0] at this
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn1.trans_lt' zero_lt_one |>.ne'
    have hreal : (bienaymeLaw μ.toMeasure).real (sizeEvent n) = 0 :=
      (mul_eq_zero.1 this).resolve_left hnR
    exact (measureReal_eq_zero_iff).1 hreal
  · intro hdvd hzero
    have := hN n (le_trans (le_max_left _ _) hn) hdvd
    have hreal : (bienaymeLaw μ.toMeasure).real (sizeEvent n) = 0 := by
      simp [measureReal_def, hzero]
    have hpos : 0 < (Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0 := mul_pos hd hp0
    rw [hreal, mul_zero, zero_sub, abs_neg, abs_of_pos hpos] at this
    linarith

end BGW.StableTrees.Attraction
