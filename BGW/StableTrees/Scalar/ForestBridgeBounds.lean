/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ForestWalkLaw
public import BGW.StableTrees.Scalar.Lattice
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.DensityPositive

/-!
# Forest bridge prefixes and uniform half-block bridge denominators

Let `W` be the walk with increments `ω i - 1`, so that `walkProb μ r x` is `P(W_r = x)`.
[Kortchemski2017] writes `φ_r(x) = P(W_r = -x)`. Conditioned on `W_n = -j`, the first `m`
offspring counts satisfy the Markov decomposition
`P(prefix = η | W_n = -j) = (∏ i, μ (η i)) * P(W_{n-m} = -(j + S_m(η))) / P(W_n = -j)`.
Here `S_m(η) = ∑ i, ((η i : ℤ) - 1)` is the walk level after the prefix. In the notation of
[Kortchemski2017],
the
suffix factor is `φ_{n-m}(S_m + j)`. The conditioning in `cond_countForestBridges_prefix_eq_tsum`
is `ProbabilityTheory.cond`, normalised by `walkProb μ n (-j)`; it is not a restriction. The
positivity hypothesis makes the conditioning set non-null. The endpoints `m = 0` and `m = n` are
included. The summand family is nonnegative and summable, with total at most one, so the real
`tsum` is never a junk value. The walk times are integer casts, and the suffix time is the cast
of the natural difference `n - m`.

The analytic results assume `StableDomain μ α a`, aperiodicity `latticeSpan μ = 1`, and `0 < M`.
`StableDomain.pos` gives `0 < a n` for every `n ≥ 1`. The first result is a uniform lower bound
`c / a n` for `P(W_n = -j)` over `1 ≤ j ≤ M * a n`. The second bounds the half-block ratio
`P(W_r = -(z + j)) / P(W_n = -j)` uniformly over `1 ≤ r`, `n ≤ 4 * r`, that frontier range and
every integer `z`, and also asserts that the denominator is positive. The factor `4` covers both
splits `r = n - ⌊n/2⌋` and `r = n - (⌊n/2⌋ + 1)` eventually. This is the bound
(`eq:ll`) in the
proof of [Kortchemski2017], Theorem 4. Small or periodic bridge masses are not claimed positive.
-/

@[expose] public section

namespace BGW.StableTrees.Scalar

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

private theorem pi_incrementSum (μ : PMF ℕ) (k : ℕ) (z : ℤ) :
    Measure.pi (fun _ : Fin k => μ.toMeasure)
        {ω | ∑ i, ((ω i : ℤ) - 1) = z} = walkLaw μ k {z} := by
  rw [walkLaw_eq_map_offspring_sum,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rfl

private theorem prefix_mass (μ : PMF ℕ) {j m n : ℕ} (hmn : m ≤ n) (A : Set (Fin m → ℕ)) :
    (Measure.pi (fun _ : Fin n => μ.toMeasure))
        (BGW.countForestBridges j n ∩
          {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A}) =
      ∑' η : Fin m → ℕ, A.indicator (fun η =>
        (∏ i, μ (η i)) *
          walkLaw μ (n - m) {-((j : ℤ) + ∑ i, ((η i : ℤ) - 1))}) η := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simp only [Nat.add_sub_cancel_left]
  rw [BGW.pi_eq_tsum_indicator, ← (Fin.appendEquiv m k).tsum_eq,
    ENNReal.tsum_prod']
  apply tsum_congr
  intro η
  have happend (ζ : Fin k → ℕ) :
      (Fin.appendEquiv m k) (η, ζ) = Fin.append η ζ := rfl
  by_cases hη : η ∈ A
  · rw [Set.indicator_of_mem hη]
    have hterm (ζ : Fin k → ℕ) :
        Set.indicator
            (BGW.countForestBridges j (m + k) ∩
              {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A})
            (fun ω => ∏ i, μ.toMeasure {ω i}) (Fin.append η ζ) =
          Set.indicator {ζ | ∑ i, ((ζ i : ℤ) - 1) =
              -((j : ℤ) + ∑ i, ((η i : ℤ) - 1))}
            (fun ζ => (∏ i, μ (η i)) * ∏ i, μ (ζ i)) ζ := by
      have hbridge : Fin.append η ζ ∈ BGW.countForestBridges j (m + k) ↔
          ∑ i, ((ζ i : ℤ) - 1) = -((j : ℤ) + ∑ i, ((η i : ℤ) - 1)) := by
        have hnat : ∑ i, Fin.append η ζ i = ∑ i, η i + ∑ i, ζ i := by
          rw [Fin.sum_univ_add]
          simp
        have hinc : ∑ i, (((Fin.append η ζ i : ℕ) : ℤ) - 1) =
            (∑ i, ((η i : ℤ) - 1)) + ∑ i, ((ζ i : ℤ) - 1) := by
          rw [Fin.sum_univ_add]
          simp
        have htotal : ∑ i, (((Fin.append η ζ i : ℕ) : ℤ) - 1) =
            ((∑ i, Fin.append η ζ i : ℕ) : ℤ) - (m + k) := by
          simp [Finset.sum_sub_distrib]
        have hpre : ∑ i, ((η i : ℤ) - 1) = ((∑ i, η i : ℕ) : ℤ) - m := by
          simp [Finset.sum_sub_distrib]
        change (∑ i, Fin.append η ζ i + j = m + k) ↔ _
        omega
      by_cases hζ : ∑ i, ((ζ i : ℤ) - 1) =
          -((j : ℤ) + ∑ i, ((η i : ℤ) - 1))
      · have hmem : Fin.append η ζ ∈ BGW.countForestBridges j (m + k) ∩
            {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A} := by
          refine ⟨hbridge.mpr hζ, ?_⟩
          simpa using hη
        have hζmem : ζ ∈ {ζ | ∑ i, ((ζ i : ℤ) - 1) =
            -((j : ℤ) + ∑ i, ((η i : ℤ) - 1))} := hζ
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hζmem]
        simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right,
          PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
      · have hmem : Fin.append η ζ ∉ BGW.countForestBridges j (m + k) ∩
            {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A} :=
          fun h => hζ (hbridge.mp h.1)
        have hζmem : ζ ∉ {ζ | ∑ i, ((ζ i : ℤ) - 1) =
            -((j : ℤ) + ∑ i, ((η i : ℤ) - 1))} := hζ
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hζmem]
    simp_rw [happend, hterm, Set.indicator_const_mul]
    rw [ENNReal.tsum_mul_left, ← pi_incrementSum, BGW.pi_eq_tsum_indicator]
    simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  · rw [Set.indicator_of_notMem hη]
    simp_rw [happend]
    apply ENNReal.tsum_eq_zero.mpr
    intro ζ
    apply Set.indicator_of_notMem
    intro hmem
    apply hη
    have := hmem.2
    simpa using this


/-- Markov decomposition of a conditioned forest bridge over an arbitrary prefix event. The left
side is the conditional measure `ProbabilityTheory.cond` of the product law given
`countForestBridges j n`, normalised by `walkProb μ n (-j)`. The hypothesis `hpos` makes that
conditioning set non-null. A prefix `η` at walk level `S = ∑ i, ((η i : ℤ) - 1)` is
completed by
a suffix of length `n - m` ending at `-(j + S)`. The summand family is nonnegative and summable.
-/
theorem cond_countForestBridges_prefix_eq_tsum (μ : PMF ℕ) {j m n : ℕ} (hmn : m ≤ n)
    (hpos : 0 < walkProb μ n (-(j : ℤ))) (A : Set (Fin m → ℕ)) :
    ((Measure.pi (fun _ : Fin n => μ.toMeasure))[|countForestBridges j n]).real
        {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A} =
      ∑' η : Fin m → ℕ, A.indicator (fun η =>
        (∏ i, (μ (η i)).toReal) *
          walkProb μ ((n - m : ℕ) : ℤ) (-((j : ℤ) + ∑ i, ((η i : ℤ) - 1))) /
            walkProb μ n (-(j : ℤ))) η := by
  let ν := Measure.pi (fun _ : Fin n => μ.toMeasure)
  let B := BGW.countForestBridges j n
  have hdenreal : walkProb μ n (-(j : ℤ)) = (ν B).toReal := by
    rw [walkProb_coe_nat]
    change (walkLaw μ n {-(j : ℤ)}).toReal = (ν B).toReal
    rw [walkLaw_neg_eq_pi_countForestBridges]
  have hdenpos : 0 < (ν B).toReal := by rwa [← hdenreal]
  have hfinite (η : Fin m → ℕ) :
      A.indicator (fun η => (∏ i, μ (η i)) *
        walkLaw μ (n - m) {-((j : ℤ) + ∑ i, ((η i : ℤ) - 1))}) η ≠ ∞ := by
    by_cases hη : η ∈ A
    · rw [Set.indicator_of_mem hη]
      exact ENNReal.mul_ne_top
        (ENNReal.prod_ne_top fun i _ => μ.apply_ne_top (η i)) (measure_ne_top _ _)
    · rw [Set.indicator_of_notMem hη]
      exact ENNReal.zero_ne_top
  change ((ν[|B]) {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A}).toReal = _
  rw [hdenreal, cond_apply (Set.to_countable B).measurableSet, prefix_mass μ hmn A]
  change ((ν B)⁻¹ * ∑' η : Fin m → ℕ, A.indicator (fun η =>
    (∏ i, μ (η i)) * walkLaw μ (n - m)
      {-((j : ℤ) + ∑ i, ((η i : ℤ) - 1))}) η).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.tsum_toReal_eq hfinite,
    ← tsum_mul_left]
  apply tsum_congr
  intro η
  by_cases hη : η ∈ A
  · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη, ENNReal.toReal_mul,
      ENNReal.toReal_prod, walkProb_coe_nat, measureReal_def]
    field_simp [hdenpos.ne']
  · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη]
    simp


/-- Uniform positive lower bound, of order `1 / a n`, for aperiodic bridge denominators on the
frontier range `1 ≤ j ≤ M * a n`. A witness `N ≥ 1` can always be chosen, and then `0 < a n`
for every `n ≥ N` by `StableDomain.pos`. -/
theorem exists_walkProb_neg_lower {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hspan : latticeSpan μ = 1) {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n j : ℕ, N ≤ n → 1 ≤ j →
      (j : ℝ) ≤ M * a n → c / a n ≤ walkProb μ n (-(j : ℤ)) := by
  have hnonempty : (Set.Icc (-M) 0).Nonempty := ⟨0, by constructor <;> linarith⟩
  obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn hnonempty
    (continuous_stableDensity h.alpha_mem).continuousOn
  set d := stableDensity α x with hddef
  have hd : 0 < d := BGW.StableTrees.stableDensity_pos h.alpha_mem x
  have hdle : ∀ b ∈ Set.Icc (-M) 0, d ≤ stableDensity α b := hxmin
  obtain ⟨N, hN⟩ := localLimit_aperiodic h hspan (half_pos hd)
  refine ⟨d / 2, half_pos hd, max N 1, fun n j hn hj hjM => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have han : 0 < a n := h.pos n hn1
  have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hneg : (-(j : ℤ) : ℝ) / a n < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hjR) han
  have hdiv : (j : ℝ) / a n ≤ M := by
    rw [div_le_iff₀ han]
    exact hjM
  have hmem : (-(j : ℤ) : ℝ) / a n ∈ Set.Icc (-M) 0 := by
    constructor
    · rw [neg_div]
      exact neg_le_neg hdiv
    · exact hneg.le
  have hll := hN n ((le_max_left N 1).trans hn) (-(j : ℤ))
  have hlo := (abs_le.1 hll).1
  simp only [Int.cast_neg, Int.cast_natCast] at hlo
  have hdlo := hdle _ hmem
  simp only [Int.cast_natCast] at hdlo
  rw [div_le_iff₀ han]
  nlinarith

/-- Uniform comparable-block ratio bound, with a positive bridge denominator: one constant serves
every block length `r` with `n ≤ 4 * r`, every frontier `1 ≤ j ≤ M * a n` and every
integer level
`z`. A witness `N ≥ 1` can always be chosen, and then `0 < a n` for every `n ≥ N`. -/
theorem exists_comparableBlock_walkProb_div_le {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hspan : latticeSpan μ = 1) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n r j : ℕ, N ≤ n → 1 ≤ r → n ≤ 4 * r →
      1 ≤ j → (j : ℝ) ≤ M * a n → ∀ z : ℤ,
        0 < walkProb μ n (-(j : ℤ)) ∧
          walkProb μ r (-(z + (j : ℤ))) / walkProb μ n (-(j : ℤ)) ≤ C := by
  obtain ⟨c, hc, N, hlower⟩ := exists_walkProb_neg_lower h hspan hM
  obtain ⟨C₀, hC₀⟩ := exists_walkProb_le h
  have hρ : 0 ≤ 1 / α := (one_div_pos.2 (by linarith [h.alpha_mem.1])).le
  obtain ⟨C₁, hC₁, hcomp⟩ :=
    (regularlyVaryingSeq h).exists_le_mul_of_le_mul h.monotone h.pos hρ 4
  let C₀' := max C₀ 0
  let K := C₀' * C₁ / c
  refine ⟨K + 1, by positivity, max N 1, fun n r j hn hr hnr hj hjM z => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have han : 0 < a n := h.pos n hn1
  have har : 0 < a r := h.pos r hr
  have hden := hlower n j hnN hj hjM
  have hdenpos : 0 < walkProb μ n (-(j : ℤ)) := (div_pos hc han).trans_le hden
  refine ⟨hdenpos, ?_⟩
  have hnum := hC₀ r hr (-(z + (j : ℤ)))
  have hnum' : walkProb μ r (-(z + (j : ℤ))) ≤ C₀' / a r :=
    hnum.trans (by gcongr; exact le_max_left _ _)
  have hanr : a n ≤ C₁ * a r := hcomp r n hr (by exact_mod_cast hnr)
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  have hnum'' : C₀' / a r ≤ C₀' * C₁ / a n := by
    rw [div_le_div_iff₀ har han]
    calc
      C₀' * a n ≤ C₀' * (C₁ * a r) := by gcongr
      _ = C₀' * C₁ * a r := by ring
  have hcoef : 0 ≤ K := by positivity
  have hid : K * (c / a n) = C₀' * C₁ / a n := by
    dsimp only [K]
    field_simp
  rw [div_le_iff₀ hdenpos]
  calc
    walkProb μ r (-(z + (j : ℤ))) ≤ C₀' / a r := hnum'
    _ ≤ C₀' * C₁ / a n := hnum''
    _ = K * (c / a n) := hid.symm
    _ ≤ (K + 1) * walkProb μ n (-(j : ℤ)) := by
      exact mul_le_mul (by linarith) hden (div_pos hc han).le (by positivity)

end BGW.StableTrees.Scalar
