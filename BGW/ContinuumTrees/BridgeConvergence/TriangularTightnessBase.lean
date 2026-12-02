/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.WalkPathTightness
public import BGW.Probability.IndependentPartialSums

/-!
# Second-moment tightness for triangular arrays of walks

Doob's maximal inequality gives uniform short-block estimates for centered triangular rows.
The existing Skorokhod modulus estimates turn these into tightness of the corresponding paths.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees

/-- Centered triangular rows with a uniform second-moment bound. -/
def TriangularSecondMomentBound (ν : ℕ → ProbabilityMeasure ℝ) (C : ℝ) : Prop :=
  ∀ n, MemLp id 2 (ν n : Measure ℝ) ∧
    (∫ x, x ∂(ν n : Measure ℝ)) = 0 ∧ (∫ x, x ^ 2 ∂(ν n : Measure ℝ)) ≤ C

private lemma memLp_coord {ν : ProbabilityMeasure ℝ}
    (hν : MemLp id 2 (ν : Measure ℝ)) (i : ℕ) :
    MemLp (fun ω : ℕ → ℝ => ω i) 2 (iidLaw ν : Measure (ℕ → ℝ)) := by
  have hν' : MemLp id 2 (Measure.map (fun ω : ℕ → ℝ => ω i)
      (iidLaw ν : Measure (ℕ → ℝ))) := by
    rw [map_coord ν i]
    exact hν
  simpa only [Function.comp_def, id_eq] using
    MeasureTheory.MemLp.comp_of_map hν' (measurable_pi_apply i).aemeasurable

private lemma integral_coord {ν : ProbabilityMeasure ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (i : ℕ) :
    (∫ ω, f (ω i) ∂(iidLaw ν : Measure (ℕ → ℝ))) = ∫ x, f x ∂ν := by
  rw [← map_coord ν i, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]

/-- A centered second-moment row has an explicit maximal tail bound. -/
theorem maxTail_le_of_secondMoment {ν : ℕ → ProbabilityMeasure ℝ} {C : ℝ}
    (hν : TriangularSecondMomentBound ν C) (n m : ℕ) {r : ℝ} (hr : 0 < r) :
    maxTail (ν n) m r ≤ 4 * ((m : ℝ) + 1) * C / r ^ 2 := by
  let P : Measure (ℕ → ℝ) := iidLaw (ν n)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hmem (i : ℕ) : MemLp (X i) 2 P := memLp_coord (hν n).1 i
  have hzero (i : ℕ) : ∫ ω, X i ω ∂P = 0 := by
    simpa only [X, P, id_eq] using (integral_coord (ν := ν n) measurable_id i).trans (hν n).2.1
  have hindep : iIndepFun X P := iIndepFun_coord (ν n)
  have hm (i : ℕ) : StronglyMeasurable (X i) := (measurable_pi_apply i).stronglyMeasurable
  have h := BGW.Probability.measure_partialSum_maximal_le hm hindep hmem hzero m hr
  rw [← ofReal_measureReal] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  change maxTail (ν n) m r ≤ _
  calc
    maxTail (ν n) m r ≤
        4 * (∑ i ∈ Finset.range (m + 1), ∫ ω, (X i ω) ^ 2 ∂P) / r ^ 2 := by
      simpa only [maxExceed, partialSum, X, P, maxTail, Finset.mem_range,
        Nat.lt_succ_iff] using hreal
    _ ≤ 4 * ((m : ℝ) + 1) * C / r ^ 2 := by
      have hs : (∑ i ∈ Finset.range (m + 1), ∫ ω, (X i ω) ^ 2 ∂P) ≤
          ((m : ℝ) + 1) * C := by
        calc
          _ ≤ ∑ _i ∈ Finset.range (m + 1), C := by
            apply Finset.sum_le_sum
            intro i _
            simpa only [X, P, id_eq] using (integral_coord (ν := ν n) (by fun_prop) i).trans_le
              (hν n).2.2
          _ = ((m : ℝ) + 1) * C := by simp
      apply div_le_div_of_nonneg_right (c := r ^ 2) _ (sq_nonneg r)
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)

/-- **Short-block estimate.** For centered rows with second moments bounded by `C`, and given
`e, q > 0`, there is a block fraction `α > 0` such that, for all large `n`, every block of at most
`α n + 2` steps has `P(max_{k ≤ m} |S_k| > e σ √n) ≤ q`. -/
theorem small_block_max {ν : ℕ → ProbabilityMeasure ℝ} {C σ : ℝ}
    (hC : 0 ≤ C) (hσ : 0 < σ) (hν : TriangularSecondMomentBound ν C)
    {e q : ℝ} (he : 0 < e) (hq : 0 < q) :
    ∃ α > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ α * n + 2 →
      maxTail (ν n) m (e * (σ * Real.sqrt n)) ≤ q := by
  let A := 4 * C / (e ^ 2 * σ ^ 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let α := q / (4 * (A + 1))
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (3 / α)
  refine ⟨α, hα, N, fun n hn m hm => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnα : 3 ≤ α * n := by
    have hh := (div_le_iff₀ hα).mp (hN.trans hnN)
    nlinarith
  have hnpos : 0 < n := by
    by_contra hn0
    have hn0' : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst n
    norm_num at hnα
  have hmn : (m : ℝ) + 1 ≤ 2 * (α * n) := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hrpos : 0 < e * (σ * Real.sqrt (n : ℝ)) :=
    mul_pos he (mul_pos hσ (Real.sqrt_pos.2 hnR))
  have htail := maxTail_le_of_secondMoment hν n m hrpos
  have hden : (e * (σ * Real.sqrt (n : ℝ))) ^ 2 = e ^ 2 * σ ^ 2 * n := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [hden] at htail
  have hbound : 4 * ((m : ℝ) + 1) * C / (e ^ 2 * σ ^ 2 * n) ≤
      2 * A * α := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hC0 : 0 ≤ C := hC
    have hmul : 4 * ((m : ℝ) + 1) * C / (e ^ 2 * σ ^ 2 * n) ≤
        4 * (2 * (α * n)) * C / (e ^ 2 * σ ^ 2 * n) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      convert mul_le_mul_of_nonneg_left hmn (show 0 ≤ 4 * C by positivity) using 1 <;> ring
    calc
      _ ≤ 4 * (2 * (α * n)) * C / (e ^ 2 * σ ^ 2 * n) := hmul
      _ = 2 * A * α := by
        dsimp [A]
        field_simp [show (n : ℝ) ≠ 0 by positivity, show e ^ 2 * σ ^ 2 ≠ 0 by positivity]
  have hAα : 2 * A * α ≤ q / 2 := by
    have hfrac : 2 * A / (4 * (A + 1)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    calc
      2 * A * α = q * (2 * A / (4 * (A + 1))) := by dsimp [α]; ring
      _ ≤ q * (1 / 2) := mul_le_mul_of_nonneg_left hfrac hq.le
      _ = q / 2 := by ring
  exact htail.trans (hbound.trans (hAα.trans (by linarith)))

private theorem horizon_tail_algebra {C σ η : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ)
    (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    4 * ((⌊(n : ℝ)⌋₊ : ℝ) + 1) * C /
        ((Real.sqrt (8 * (C + 1) / (η * σ ^ 2))) ^ 2 * σ ^ 2 * n) ≤ η := by
  let K := Real.sqrt (8 * (C + 1) / (η * σ ^ 2))
  have hK : 0 < K := by dsimp [K]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : (⌊(n : ℝ)⌋₊ : ℝ) + 1 ≤ 2 * n := by
    have hf : (⌊(n : ℝ)⌋₊ : ℝ) ≤ n := Nat.floor_le (Nat.cast_nonneg n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num at hf ⊢
    linarith
  have hnum : 4 * ((⌊(n : ℝ)⌋₊ : ℝ) + 1) * C ≤ 8 * (C + 1) * n := by
    have hmul := mul_le_mul_of_nonneg_left hM hC
    nlinarith
  have hKsq : K ^ 2 = 8 * (C + 1) / (η * σ ^ 2) := by
    dsimp [K]
    rw [Real.sq_sqrt]
    positivity
  change 4 * ((⌊(n : ℝ)⌋₊ : ℝ) + 1) * C / (K ^ 2 * σ ^ 2 * n) ≤ η
  apply (div_le_iff₀ (by positivity)).2
  have heq : η * (K ^ 2 * σ ^ 2 * n) = 8 * (C + 1) * n := by
    rw [hKsq]
    field_simp [hη.ne', hσ.ne']
  rw [heq]
  exact hnum

/-- **Horizon bound.** For centered rows with second moments bounded by `C` and `n ≥ 1`, the
maximum of the first `n + 1` partial sums exceeds `K σ √n`, with
`K = √(8 (C + 1) / (η σ²))`, with probability at most `η`. -/
theorem maxTail_horizon_bound {ν : ℕ → ProbabilityMeasure ℝ} {C σ : ℝ}
    (hC : 0 ≤ C) (hσ : 0 < σ) (hν : TriangularSecondMomentBound ν C)
    {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    maxTail (ν n) ⌊(n : ℝ)⌋₊
      (Real.sqrt (8 * (C + 1) / (η * σ ^ 2)) * (σ * Real.sqrt n)) ≤ η := by
  let K := Real.sqrt (8 * (C + 1) / (η * σ ^ 2))
  have hK : 0 < K := by dsimp [K]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnB : 0 < σ * Real.sqrt (n : ℝ) := mul_pos hσ (Real.sqrt_pos.2 hnR)
  have htail := maxTail_le_of_secondMoment hν n ⌊(n : ℝ)⌋₊ (mul_pos hK hnB)
  have hden : (K * (σ * Real.sqrt (n : ℝ))) ^ 2 = K ^ 2 * σ ^ 2 * n := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [hden] at htail
  exact htail.trans (horizon_tail_algebra hC hσ hη hn)

/-- **Uniform path bound.** For centered rows with second moments bounded by `C` and `n ≥ 1`, the
step path normalized by `σ√n` leaves `[-K, K]`, with `K = √(8 (C + 1) / (η σ²))`, with
probability at most `η`. -/
theorem triangular_stepPath_not_memIcc {ν : ℕ → ProbabilityMeasure ℝ} {C σ : ℝ}
    (hC : 0 ≤ C) (hσ : 0 < σ) (hν : TriangularSecondMomentBound ν C)
    {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    (stepPathLaw (ν n) 1 (fun n => σ * Real.sqrt n) n : Measure (D 1 ℝ))
        {f | ∃ t, f t ∉ Set.Icc
          (-Real.sqrt (8 * (C + 1) / (η * σ ^ 2)))
          (Real.sqrt (8 * (C + 1) / (η * σ ^ 2)))} ≤ ENNReal.ofReal η := by
  let K := Real.sqrt (8 * (C + 1) / (η * σ ^ 2))
  have hK : 0 < K := by dsimp [K]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnB : 0 < σ * Real.sqrt (n : ℝ) := mul_pos hσ (Real.sqrt_pos.2 hnR)
  have h := stepPathLaw_not_mem_Icc_le (ν n) (show (0 : ℝ) < 1 by norm_num)
    (fun n => σ * Real.sqrt n) n hnB K
  exact h.trans (ENNReal.ofReal_le_ofReal (by
    simpa only [mul_one] using maxTail_horizon_bound hC hσ hν hη hn))


end BGW.Probability.BridgeConvergence
