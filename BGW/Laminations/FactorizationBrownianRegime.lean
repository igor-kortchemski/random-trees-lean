/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductions
import BGW.Laminations.FactorizationBrownianRegimeComparison
import BGW.Multitype.TwoType.BorelZeroDensity
import BGW.Probability.SkorokhodLift
import BGW.Laminations.FactorizationBrownianRegimeAux

/-!
# Brownian regime of [FerayKortchemski2018]: random assembly

The main statement is [FerayKortchemski2018, `thm:cvlam`](ii): when both square-root ratios
`K / sqrt n` and `(n - K) / sqrt n` diverge, the factorization chords and the dotted prefix
partition of one uniform minimal factorization converge jointly to one Brownian triangulation
repeated twice. The constructed Brownian triangulation law is carried by continuous coding
excursions, which is the common support predicate of the complementary and joint reductions.

## Assembly

* On the valid tail, `J = n - K - 1` is the complementary prefix index and `H = min K J`. Both
  square-root ratios of `H` diverge and `H / n ∈ [0, 1/2]`, so every subsequence has a further
  one with `H / n → γ ∈ [0, 1/2]`.
* Along it, `AuxRegime.tendsto_dottedPrefixLaw_of_ratio` gives dotted convergence in law
  at `H`: the prefix/tree law is transferred to the shifted-root law, D1 and (at positive
  density) both D2 errors are combined by Slutsky's theorem, the observation is lifted by
  `exists_tendsto_ae_observed_lift`, and the reindexed criterion is applied samplewise.
* `tendsto_dottedPrefixLaw_of_complement` transfers the convergence at `H` to its complementary
  index, the two convergent sequences are spliced at `K`, and `tendsto_prefixChordsAndDottedPartitionLaw_of_dottedPrefixLaw`
  gives the joint law.

Assembly uses the reindexed criterion
`tendsto_dottedCompacts_of_D0_D1_D2_of_C1_reindexed` and the varying-space Slutsky lemma
`BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error`. At zero density the two error
coordinates are exactly `(0, 0)`. The support witness is shifted by `f 0`, preserving the
coding-excursion properties. The compacts-level formulation of `lem:reduction_FtoK` gives a
conclusion about compact sets.

## Sources

[FerayKortchemski2018]: `thm:cvlam`(ii), `prop:cvBH`, `prop:cvLamDetermBrownien` and the proof of
`thm:cvlam`(ii), whose two cases (`K ≤ n / 2` and `K > n / 2`) are organized here through `H`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open BGW BGW.Skorokhod
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations.LongCycleFactorization

open BGW.Combinatorics.NonCrossing
open BGW.Multitype.TwoType

noncomputable section

/-- Almost every constructed Brownian triangulation has the continuous coding-excursion
representation required by the law-level reductions. The witness is existential; no path
selection or path normalization is exported. -/
theorem ae_brownianTriangulationLaw_isCodingExcursion :
    ∀ᵐ L ∂(brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, IsCodingExcursion f ∧ L = continuousCompacts f :=
  AuxRegime.ae_isCodingExcursion

/-- The minimum of the prefix index and its complement: both square-root ratios diverge, it is
eventually a valid nonempty prefix index, and its density lies in `[0, 1/2]`. -/
private theorem minIndex_regime (K : ℕ → ℕ)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hsqrtComplement : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / Real.sqrt n)
      atTop atTop) :
    Tendsto (fun n => ((min (K n) (n - K n - 1) : ℕ) : ℝ) / Real.sqrt n) atTop atTop ∧
      (∀ᶠ n in atTop, 1 ≤ min (K n) (n - K n - 1) ∧ min (K n) (n - K n - 1) < n) ∧
      ∀ n, ((min (K n) (n - K n - 1) : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hc1 : Tendsto (fun n => ((n - K n - 1 : ℕ) : ℝ) / Real.sqrt n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-1) hsqrtComplement)
    filter_upwards [eventually_ge_atTop 1,
      tendsto_atTop.1 hsqrtComplement 1] with n hn hpos
    have hsq : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.one_le_sqrt]
      exact_mod_cast hn
    have hsq0 : (0 : ℝ) < Real.sqrt n := lt_of_lt_of_le one_pos hsq
    have hnK : 1 ≤ n - K n := by
      by_contra h
      have h0 : n - K n = 0 := by omega
      rw [h0, Nat.cast_zero, zero_div] at hpos
      linarith
    have hcast : ((n - K n - 1 : ℕ) : ℝ) = ((n - K n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hnK, Nat.cast_one]
    rw [hcast, sub_div]
    have hinv : 1 / Real.sqrt n ≤ 1 := by
      rw [div_le_one hsq0]
      exact hsq
    linarith
  have hmin : Tendsto (fun n => ((min (K n) (n - K n - 1) : ℕ) : ℝ) / Real.sqrt n)
      atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 hsqrt b, tendsto_atTop.1 hc1 b] with n h1 h2
    rw [Nat.cast_min, ← min_div_div_right (Real.sqrt_nonneg _)]
    exact le_min h1 h2
  refine ⟨hmin, ?_, fun n => ⟨by positivity, ?_⟩⟩
  · filter_upwards [tendsto_atTop.1 hmin 1, eventually_ge_atTop 1] with n h1 hn
    have hle := min_le_right (K n) (n - K n - 1)
    refine ⟨?_, by omega⟩
    by_contra h0
    have h0' : min (K n) (n - K n - 1) = 0 := by omega
    rw [h0', Nat.cast_zero, zero_div] at h1
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hnR]
      have h2 : 2 * min (K n) (n - K n - 1) ≤ n := by
        have := min_le_left (K n) (n - K n - 1)
        have := min_le_right (K n) (n - K n - 1)
        omega
      have h2R : (2 : ℝ) * ((min (K n) (n - K n - 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
      linarith

/-- Dotted convergence in law at `H = min K (n - K - 1)`: every subsequence has a further one
along which `H / n` converges in `[0, 1/2]`, where the random assembly applies. -/
private theorem tendsto_dottedPrefixLaw_minIndex (K : ℕ → ℕ)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hsqrtComplement : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / Real.sqrt n)
      atTop atTop) :
    Tendsto (fun n => dottedPrefixLaw n (min (K n) (n - K n - 1))) atTop
      (𝓝 brownianTriangulationLaw) := by
  obtain ⟨hHsqrt, hHpos, hHhalf⟩ := minIndex_regime K hsqrt hsqrtComplement
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨γ, hγ, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).tendsto_subseq
    (x := fun j => ((min (K (ns j)) (ns j - K (ns j) - 1) : ℕ) : ℝ) / ns j)
    fun j => hHhalf (ns j)
  have hm : Tendsto (fun j => ns (φ j)) atTop atTop := hns.comp hφ.tendsto_atTop
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hm.eventually hHpos)
  refine ⟨fun j => φ (j + j₀), ?_⟩
  have hshift : Tendsto (fun j => j + j₀) atTop atTop := tendsto_add_atTop_nat j₀
  have hm' : Tendsto (fun j => ns (φ (j + j₀))) atTop atTop := hm.comp hshift
  exact AuxRegime.tendsto_dottedPrefixLaw_of_ratio (fun j => ns (φ (j + j₀)))
    (fun j => min (K (ns (φ (j + j₀)))) (ns (φ (j + j₀)) - K (ns (φ (j + j₀))) - 1)) hm'
    (fun j => (hj₀ (j + j₀) (by omega)).1) (fun j => (hj₀ (j + j₀) (by omega)).2)
    hγ.1 (by linarith [hγ.2]) (hHsqrt.comp hm') (hlim.comp hshift)

/-- Dotted convergence in law at `K`: the convergence at `H` and, through the complementary
reduction, at its complementary index are spliced at `K`. -/
private theorem tendsto_dottedPrefixLaw_brownianRegime (K : ℕ → ℕ)
    (hK : ∀ᶠ n in atTop, K n < n)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hsqrtComplement : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / Real.sqrt n)
      atTop atTop) :
    Tendsto (fun n => dottedPrefixLaw n (K n)) atTop (𝓝 brownianTriangulationLaw) := by
  have hA := tendsto_dottedPrefixLaw_minIndex K hsqrt hsqrtComplement
  have hB : Tendsto (fun n => dottedPrefixLaw n (n - min (K n) (n - K n - 1) - 1)) atTop
      (𝓝 brownianTriangulationLaw) := by
    refine tendsto_dottedPrefixLaw_of_complement (fun n => n - min (K n) (n - K n - 1) - 1) ?_ _
      ae_brownianTriangulationLaw_isCodingExcursion (hA.congr' ?_)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      omega
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hle := min_le_right (K n) (n - K n - 1)
      have heq : n - (n - min (K n) (n - K n - 1) - 1) - 1 = min (K n) (n - K n - 1) := by
        omega
      rw [heq]
  rw [tendsto_nhds]
  intro U hU hμU
  filter_upwards [(tendsto_nhds.1 hA) U hU hμU, (tendsto_nhds.1 hB) U hU hμU, hK]
    with n h1 h2 h3
  change dottedPrefixLaw n (K n) ∈ U
  rcases le_or_gt (K n) (n - K n - 1) with h | h
  · have heq : K n = min (K n) (n - K n - 1) := (min_eq_left h).symm
    rw [heq]
    exact h1
  · have heq : K n = n - min (K n) (n - K n - 1) - 1 := by
      rw [min_eq_right h.le]
      omega
    rw [heq]
    exact h2

/-- [FerayKortchemski2018, `thm:cvlam`(ii)]: random assembly in the Brownian regime.
Both coordinates use the same uniform minimal factorization and converge jointly to the
diagonal of the constructed Brownian triangulation law. The hypothesis `hK` is the source's
standing `K_n ≤ n - 1`; eventual positivity of the natural difference `n - K n` follows from
`hsqrtComplement`. -/
theorem tendsto_prefixChordsAndDottedPartitionLaw_brownianRegime (K : ℕ → ℕ)
    (hK : ∀ᶠ n in atTop, K n < n)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hsqrtComplement : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / Real.sqrt n)
      atTop atTop) :
    Tendsto (fun n => prefixChordsAndDottedPartitionLaw n (K n)) atTop
      (𝓝 (brownianTriangulationLaw.map fun L => (L, L))) :=
  tendsto_prefixChordsAndDottedPartitionLaw_of_dottedPrefixLaw K _ ae_brownianTriangulationLaw_isCodingExcursion
    (tendsto_dottedPrefixLaw_brownianRegime K hK hsqrt hsqrtComplement)

end

end BGW.Laminations.LongCycleFactorization
