/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.SmallEndpointLLT
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares
import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge
import Mathlib.Probability.Moments.Variance

/-!
# Small-endpoint bridge square sums

For natural-valued steps with positive masses at zero and one, the raw sum of squared bridge
increments divided by the endpoint tends to one in probability as the endpoint tends to
infinity sublinearly in the number of steps. Negative exponential tilts match the endpoint
mean eventually. A fixed positive tilt transfers the result to simply generated bridges
whose nonnegative weights have a generating series of positive radius.

For [KortchemskiMarzouk2021], Theorem 3.2(i), coverage is partial and PMF-only.
The existing bulk path theorems require an exponential-moment neighbourhood, tilts tending to
zero, and all-row positive normalizers.
The bulk square-sum clause of Theorem 3.2(i) remains outside this
formalization. For 3.2(ii),
`smallEndpointSquaredIncrementSum_tendsto` and
`smallEndpointWeightedSquaredIncrementSum_tendsto` prove the PMF and weighted square limits.
The existing PMF path theorem `smallEndpointMovingBridge_tendsto` requires a mean-matched
tilt and all-row admissibility; this module supplies the matching tilt eventually and eventual
admissibility, but no general weighted path wrapper. For 3.2(iii), the existing exports
`largeEndpointWeightedBridge_tendsto` and
`largeEndpointWeightedSquaredIncrementSum_tendsto` cover the weighted path and square limits
under their stated large-endpoint hypotheses; this module does not extend those results.
Moderate condensation remains outside this formalization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

private theorem summable_tilt_power (μ : PMF ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (p : ℕ) : Summable (fun k : ℕ => (k : ℝ) ^ p * (μ k).toReal * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
  refine (summable_pow_mul_geometric_of_norm_lt_one p hnorm).of_nonneg_of_le
    (fun _ => by positivity) (fun k => ?_)
  have h : (μ k).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one k)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) h) (pow_nonneg hq.le _)

private theorem exp_log_mul_nat {q : ℝ} (hq : 0 < q) (k : ℕ) :
    Real.exp (Real.log q * (k : ℝ)) = q ^ k := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hq]

private theorem summable_negTilt (μ : PMF ℕ) {θ : ℝ} (hθ : θ < 0) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal) := by
  have he := summable_tilt_power μ (Real.exp_pos θ) (Real.exp_lt_one_iff.2 hθ) 0
  simpa only [pow_zero, one_mul, mul_comm ((μ _).toReal), ← exp_log_mul_nat
    (Real.exp_pos θ), Real.log_exp] using he

private theorem stepMean_logTilt (μ : PMF ℕ) {q : ℝ} (hq : 0 < q)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log q * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ (Real.log q) hθ) = tiltMean (stepWeights μ) q := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, tiltMass, tiltMean]
  simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, pow_one, exp_log_mul_nat hq]
  congr 1 <;> (apply tsum_congr; intro k; ring)

private theorem match_below_one (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {m : ℝ} (hm : 0 < m) (hm₁ : m < tiltMean (stepWeights μ) (1 / 2)) :
    ∃ θ : ℝ, ∃ hneg : θ < 0, stepMean (tiltedStepLaw μ θ (summable_negTilt μ hneg)) = m := by
  have hw0 : stepWeights μ 0 ≠ 0 :=
    (ENNReal.toNNReal_pos hμ0 (PMF.apply_ne_top _ _)).ne'
  have hi : leastPositiveDegree (stepWeights μ) = 0 := by
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ {k | stepWeights μ k ≠ 0} from hw0))
  have hs (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
      Summable (fun k : ℕ => (stepWeights μ k : ℝ) * q ^ k) ∧
        Summable (fun k : ℕ => (k : ℝ) * (stepWeights μ k : ℝ) * q ^ k) := by
    simpa only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, pow_zero, pow_one, one_mul]
      using And.intro (summable_tilt_power μ hq.1 hq.2 0) (summable_tilt_power μ hq.1 hq.2 1)
  obtain ⟨q, hq, hq₁, hqm⟩ := exists_tilt_mean (stepWeights μ) 1 ⟨0, hw0⟩ hs
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num) (by simpa [hi] using hm) hm₁
  exact ⟨Real.log q, Real.log_neg hq hq₁, (stepMean_logTilt μ hq _).trans hqm⟩

private theorem tiltMean_half_pos (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) :
    0 < tiltMean (stepWeights μ) (1 / 2) := by
  unfold tiltMean
  simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal]
  apply div_pos
  · have hs := summable_tilt_power μ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) 1
    simp only [pow_one] at hs
    apply lt_of_lt_of_le _ (hs.le_tsum 1 fun _ _ => by positivity)
    simpa using half_pos (ENNReal.toReal_pos hμ1 (PMF.apply_ne_top μ 1))
  · have hs := summable_tilt_power μ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) 0
    simp only [pow_zero, one_mul] at hs
    apply lt_of_lt_of_le _ (hs.le_tsum 0 fun _ _ => by positivity)
    simpa using ENNReal.toReal_pos hμ0 (PMF.apply_ne_top μ 0)

private theorem eventually_endpoint_pos {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, 0 < (x n : ℝ) :=
  (hx.eventually_gt_atTop 0).mono fun _ hn => by exact_mod_cast hn

/-- If `μ 0, μ 1 ≠ 0`, `x → ∞` and `x n / n → 0`, there are negative log-tilts `θ n`
with summable exponential series such that `stepMean (movingStepLaw μ θ hθ n) = x n / n`
for all large `n`. Earlier rows carry arbitrary negative tilts. `stepMean` is totalized,
but every row here is summable. Without `x → ∞` the match fails at rows with `x n = 0`. -/
theorem exists_smallEndpoint_matchingTilt (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (x : ℕ → ℕ)
    (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ (θ : ℕ → ℝ)
      (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)),
      (∀ n, θ n < 0) ∧
        ∀ᶠ n in atTop, stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ) := by
  classical
  let m (n : ℕ) := (x n : ℝ) / (n : ℝ)
  let good (n : ℕ) := 0 < m n ∧ m n < tiltMean (stepWeights μ) (1 / 2)
  have pick (n : ℕ) (hn : good n) := match_below_one μ hμ0 hn.1 hn.2
  let θ (n : ℕ) := if hn : good n then (pick n hn).choose else -1
  have hneg (n : ℕ) : θ n < 0 := by
    unfold θ
    split
    · rename_i hn
      exact (pick n hn).choose_spec.choose
    · norm_num
  refine ⟨θ, fun n => summable_negTilt μ (hneg n), hneg, ?_⟩
  filter_upwards [eventually_endpoint_pos hx, eventually_gt_atTop (0 : ℕ),
    hxn.eventually (gt_mem_nhds (tiltMean_half_pos μ hμ0 hμ1))] with n hxpos hn hlt
  have hg : good n := ⟨div_pos hxpos (by exact_mod_cast hn), hlt⟩
  change stepMean (tiltedStepLaw μ (θ n) _) = m n
  revert hneg
  simp only [θ, dite_eq_left hg]
  exact fun _ => (pick n hg).choose_spec.choose_spec

private def unitBridgeVec (n m : ℕ) : Fin n → ℕ := fun i => if (i : ℕ) < m then 1 else 0

private theorem sum_unitBridgeVec {n m : ℕ} (hm : m ≤ n) : ∑ i, unitBridgeVec n m i = m := by
  simp only [unitBridgeVec]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then 1 else 0) n]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add, Finset.sum_congr rfl
      (fun i hi => by simp [Finset.mem_range.mp hi] : ∀ i ∈ Finset.range m,
        (if i < m then 1 else 0) = 1),
    Finset.sum_congr rfl (fun i _ => by simp : ∀ i ∈ Finset.range k,
        (if m + i < m then 1 else 0) = 0)]
  simp

/-- The two positive atoms provide a bridge to every sufficiently small endpoint:
`x n ≤ n` eventually, so the vector with `x n` ones is a positive-weight bridge.
The vanishing-density hypothesis suffices for eventual admissibility. -/
theorem eventually_smallEndpoint_normalizer_pos (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (x : ℕ → ℕ)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), hxn.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hlt
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hle : x n ≤ n := by exact_mod_cast ((div_lt_one hn').mp hlt).le
  let p : WeightedBridge.Bridge n (x n) := ⟨unitBridgeVec n (x n), sum_unitBridgeVec hle⟩
  rw [WeightedBridge.normalizer]
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨p, Finset.mem_univ _, ?_⟩
  rw [WeightedBridge.weight]
  apply Finset.prod_pos
  intro i _
  apply ENNReal.toNNReal_pos
  · change μ (unitBridgeVec n (x n) i) ≠ 0
    unfold unitBridgeVec
    split_ifs <;> assumption
  · exact PMF.apply_ne_top _ _

namespace SmallEndpointSquares

open BGW.Skorokhod BGW.Probability.RealWalk

private noncomputable abbrev iidBlock (ν : PMF ℕ) (k : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi fun _ => ν.toMeasure

/-- Degree-four integrability for a negatively tilted step law. This is a local version of
`integrable_negTilt_pow` from `SmallEndpointBridge`. -/
private theorem tilted_fourth_integrable (μ : PMF ℕ) {θ : ℝ} (hneg : θ < 0)
    (hθ : Summable (fun j : ℕ => Real.exp (θ * (j : ℝ)) * (μ j).toReal)) :
    Integrable (fun j : ℕ => (j : ℝ) ^ 4) (tiltedStepLaw μ θ hθ).toMeasure := by
  rw [integrable_pmf_iff]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    ((Real.summable_pow_mul_exp_neg_nat_mul 4 (neg_pos.mpr hneg)).div_const (tiltMass μ θ))
  rw [neg_neg, Real.norm_of_nonneg (by positivity), tiltedStepLaw_apply_toReal]
  rw [mul_comm (_ / _) (_ ^ 4), ← mul_div_assoc]
  have h : (μ j).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one j)
  apply div_le_div_of_nonneg_right _ (tiltMass_eq_toReal μ θ ▸ ENNReal.toReal_nonneg)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg _) h)
    (pow_nonneg (Nat.cast_nonneg _) _)

private theorem iidSquare_tail (ν : PMF ℕ)
    (hν : Integrable (fun j : ℕ => (j : ℝ) ^ 4) ν.toMeasure)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    iidBlock ν k {u | r < |squaredIncrementSum u - k * stepRawMoment ν 2|} ≤
      ENNReal.ofReal ((k : ℝ) * stepRawMoment ν 4 / r ^ 2) := by
  let f (j : ℕ) : ℝ := (j : ℝ) ^ 2
  have hf₄ : Integrable (fun j => (f j) ^ 2) ν.toMeasure := by
    simpa only [f, ← pow_mul] using hν
  have hf : MemLp f 2 ν.toMeasure :=
    (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).2 hf₄
  have hcoord (i : Fin k) : MemLp (fun u : Fin k → ℕ => f (u i)) 2 (iidBlock ν k) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have heq : squaredIncrementSum (n := k) = ∑ i : Fin k, fun u : Fin k → ℕ => f (u i) := by
    funext u
    simp [squaredIncrementSum, f, Finset.sum_apply]
  have hs : MemLp (squaredIncrementSum (n := k)) 2 (iidBlock ν k) := by
    have hsum : squaredIncrementSum (n := k) = fun u => ∑ i : Fin k, f (u i) := by
      rw [heq]
      funext u
      rw [Finset.sum_apply]
    rw [hsum]
    exact memLp_finsetSum Finset.univ (fun i _ => hcoord i)
  have h₂ : (∫ j, f j ∂ν.toMeasure) = stepRawMoment ν 2 := by
    rw [PMF.integral_eq_tsum _ _ (hf.integrable (by norm_num))]
    simp only [stepRawMoment, f, smul_eq_mul, mul_comm]
  have h₄ : (∫ j, (f j) ^ 2 ∂ν.toMeasure) = stepRawMoment ν 4 := by
    rw [PMF.integral_eq_tsum _ _ hf₄]
    simp only [stepRawMoment, f, ← pow_mul, smul_eq_mul, mul_comm]

  have hmean : (∫ u, squaredIncrementSum u ∂iidBlock ν k) = k * stepRawMoment ν 2 := by
    rw [heq]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hi (i : Fin k) : (∫ u, f (u i) ∂iidBlock ν k) = stepRawMoment ν 2 :=
      calc
        _ = ∫ j, f j ∂((iidBlock ν k).map (fun u => u i)) :=
          (integral_map (measurable_of_countable (fun u : Fin k → ℕ => u i)).aemeasurable
            (measurable_of_countable f).aestronglyMeasurable).symm
        _ = _ := by
          rw [(measurePreserving_eval (fun _ : Fin k => ν.toMeasure) i).map_eq, h₂]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : variance (squaredIncrementSum (n := k)) (iidBlock ν k) ≤
      k * stepRawMoment ν 4 := by
    rw [heq, variance_sum_pi (X := fun _ : Fin k => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (h₄ ▸ variance_le_expectation_sq hf.aestronglyMeasurable) (Nat.cast_nonneg _)
  have hC := meas_ge_le_variance_div_sq hs hr
  rw [hmean] at hC
  exact (measure_mono (fun _ hu => (show r < _ from hu).le)).trans
    (hC.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))

private theorem iidSquare_normalized_tail (ν : PMF ℕ)
    (hν : Integrable (fun j : ℕ => (j : ℝ) ^ 4) ν.toMeasure)
    {k n x : ℕ} (hkn : k ≤ n) (hn : 0 < n) (hx : 0 < x)
    (h4 : stepRawMoment ν 4 ≤ 2 * ((x : ℝ) / n))
    {δ : ℝ} (hδ : 0 < δ)
    (h2 : dist ((k : ℝ) * stepRawMoment ν 2 / x) (1 / 2) ≤ δ / 2) :
    iidBlock ν k {u | δ < dist (squaredIncrementSum u / x) (1 / 2)} ≤
      ENNReal.ofReal (8 / ((x : ℝ) * δ ^ 2)) := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsub : {u : Fin k → ℕ | δ < dist (squaredIncrementSum u / x) (1 / 2)} ⊆
      {u | (x : ℝ) * (δ / 2) < |squaredIncrementSum u - k * stepRawMoment ν 2|} := by
    intro u hu
    change δ < dist (squaredIncrementSum u / x) (1 / 2) at hu
    have ht := dist_triangle (squaredIncrementSum u / x)
      ((k : ℝ) * stepRawMoment ν 2 / x) (1 / 2)
    have h := show δ / 2 < dist (squaredIncrementSum u / x)
        ((k : ℝ) * stepRawMoment ν 2 / x) by linarith
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hx', lt_div_iff₀ hx'] at h
    exact mul_comm (δ / 2) (x : ℝ) ▸ h
  have hk4 : (k : ℝ) * stepRawMoment ν 4 ≤ 2 * (x : ℝ) := by
    calc
      _ ≤ (k : ℝ) * (2 * ((x : ℝ) / n)) := by gcongr
      _ ≤ (n : ℝ) * (2 * ((x : ℝ) / n)) := by gcongr
      _ = _ := by field_simp
  refine (measure_mono hsub).trans ((iidSquare_tail ν hν k (mul_pos hx' (half_pos hδ))).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * (x : ℝ) / ((x : ℝ) * (δ / 2)) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

private noncomputable def sampleTime {a : ℝ≥0} {n j : ℕ}
    (hj : j ≤ ⌊(a : ℝ) * n⌋₊) : Icc (0 : ℝ) (a : ℝ) :=
  ⟨(j : ℝ) / n, by positivity, by
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_le_iff₀ hn']
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))⟩

private noncomputable def sampledSum {a : ℝ≥0} {n j : ℕ}
    (hj : j ≤ ⌊(a : ℝ) * n⌋₊) (m : ℕ) (B : ℝ) (y : D (a : ℝ) ℝ) : ℝ :=
  y (sampleTime hj) * B + (m : ℝ) * (sampleTime hj : ℝ)

private noncomputable def sampledSquares {a : ℝ≥0} {k n : ℕ}
    (hk : k ≤ ⌊(a : ℝ) * n⌋₊) (m : ℕ) (B : ℝ) (y : D (a : ℝ) ℝ) : ℝ :=
  ∑ i : Fin k, (sampledSum (i.isLt.trans_le hk) m B y -
    sampledSum (i.isLt.le.trans hk) m B y) ^ 2

private theorem measurable_sampledSquares {a : ℝ≥0} {k n : ℕ}
    (hk : k ≤ ⌊(a : ℝ) * n⌋₊) (m : ℕ) (B : ℝ) :
    Measurable (sampledSquares hk m B) := by
  unfold sampledSquares
  refine Finset.measurable_sum _ fun i _ => ?_
  have h (j : ℕ) (hj : j ≤ ⌊(a : ℝ) * n⌋₊) : Measurable (sampledSum hj m B) :=
    ((measurable_eval (E := ℝ) (sampleTime hj)).mul_const _).add_const _
  exact ((h _ _).sub (h _ _)).pow_const _

private theorem sampledSum_restrict {a : ℝ≥0} (ha : (a : ℝ) ≤ 1)
    {n j : ℕ} (hj : j ≤ ⌊(a : ℝ) * n⌋₊) (hn : 0 < n)
    (m : ℕ) {B : ℝ} (hB : B ≠ 0) (ω : ℕ → ℕ) :
    sampledSum hj m B (BGW.Skorokhod.restrict ha (movingWalkPath m B n ω)) =
      partialSum (fun i => (ω i : ℝ)) j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * ((j : ℝ) / n)⌋₊ /
    B - (m : ℝ) / B * ((j : ℝ) / n)) * B + (m : ℝ) * ((j : ℝ) / n) = _
  rw [mul_div_cancel₀ _ hn', Nat.floor_natCast]
  field_simp
  ring

private theorem sampledSquares_restrict {a : ℝ≥0} (ha : (a : ℝ) ≤ 1)
    {k n : ℕ} (hk : k ≤ ⌊(a : ℝ) * n⌋₊) (hn : 0 < n)
    (m : ℕ) {B : ℝ} (hB : B ≠ 0) (ω : ℕ → ℕ) :
    sampledSquares hk m B (BGW.Skorokhod.restrict ha (movingWalkPath m B n ω)) =
      squaredIncrementSum (fun i : Fin k => ω i) := by
  unfold sampledSquares squaredIncrementSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sampledSum_restrict ha _ hn m hB, sampledSum_restrict ha _ hn m hB]
  simp [partialSum, Finset.sum_range_succ]

/-- Measurability of the moving-walk path. This is a local version of
`measurable_movingWalkPath` from `TiltedA2`. -/
private theorem measurable_movingPath (m : ℕ) (B : ℝ) (n : ℕ) :
    Measurable (movingWalkPath m B n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (movingWalkPath m B n)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
    dense_univ zero_le_one (Set.mem_univ _)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have heval : Measurable (fun ω : ℕ → ℕ => movingWalkPath m B n ω t) := by
    change Measurable (fun ω : ℕ → ℕ =>
      (∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (ω i : ℝ)) / B -
        (m / B) * (t : ℝ))
    fun_prop
  exact heval.comap_le

private theorem bridge_prefix_tail (μ : PMF ℕ) (θ : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (θ n * (j : ℝ)) * (μ j).toReal))
    (B : ℕ → ℝ) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) {k n : ℕ}
    (hn : 0 < n) (hk : k ≤ ⌊(a : ℝ) * n⌋₊) (hkn : k ≤ n) (hB : B n ≠ 0)
    (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) {C : ℝ}
    (hC : ∀ y, movingPrefixDensity (movingStepLaw μ θ hθ) x B n a y ≤ C)
    (δ : ℝ) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
    (WeightedBridge.law (stepWeights μ) n (x n) hpos).toMeasure
      {p | δ < dist (squaredIncrementSum (fun i : Fin k => p.val (Fin.castLE hkn i)) /
        (x n : ℝ)) (1 / 2)} ≤ ENNReal.ofReal C *
      iidBlock (movingStepLaw μ θ hθ n) k
        {u | δ < dist (squaredIncrementSum u / (x n : ℝ)) (1 / 2)} := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let ν := movingStepLaw μ θ hθ n
  let E : Set (D (a : ℝ) ℝ) :=
    {y | δ < dist (sampledSquares hk (x n) (B n) y / (x n : ℝ)) (1 / 2)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (((measurable_sampledSquares hk _ _).div_const _).dist measurable_const)
  let ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
  let res := BGW.Skorokhod.restrict (E := ℝ) ha'
  have hres : Measurable res := measurable_restrict _
  have hbridge :
      (prefixLaw (movingBridgeLaw μ x B n hpos) a ha.2.le : Measure (D (a : ℝ) ℝ)) E =
        (WeightedBridge.law (stepWeights μ) n (x n) hpos).toMeasure
          {p | δ < dist (squaredIncrementSum (fun i : Fin k => p.val (Fin.castLE hkn i)) /
            (x n : ℝ)) (1 / 2)} := by
    change ((Measure.map res (Measure.map
      (fun p : WeightedBridge.Bridge n (x n) =>
        movingWalkPath (x n) (B n) n (extendIncrements p.val))
      (WeightedBridge.law (stepWeights μ) n (x n) hpos).toMeasure)) E) = _
    rw [Measure.map_apply hres hE, Measure.map_apply measurable_from_top (hres hE)]
    congr 1
    ext p
    change δ < dist (sampledSquares hk (x n) (B n)
      (res (movingWalkPath (x n) (B n) n (extendIncrements p.val))) / (x n : ℝ)) _ ↔ _
    rw [sampledSquares_restrict ha' hk hn _ hB]
    simp only [extendIncrements, fun i : Fin k => i.isLt.trans_le hkn, ↓reduceDIte]
    rfl
  have hwalk :
      (prefixLaw (movingWalkLaw (movingStepLaw μ θ hθ) x B n) a ha.2.le :
        Measure (D (a : ℝ) ℝ)) E =
      iidBlock ν k {u | δ < dist (squaredIncrementSum u / (x n : ℝ)) (1 / 2)} := by
    let A : Set (Fin k → ℕ) := {u | δ < dist (squaredIncrementSum u / (x n : ℝ)) (1 / 2)}
    let proj (ω : ℕ → ℕ) (i : Fin k) := ω (i : ℕ)
    have hπ : Measure.map proj (natIidLaw ν : Measure (ℕ → ℕ)) = iidBlock ν k := by
      change Measure.map (fun (ω : ℕ → ℕ) (i : Fin k) => ω (i : ℕ))
        (Measure.infinitePi (fun _ : ℕ => ν.toMeasure)) = _
      rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin k => (i : ℕ))
        Fin.val_injective, Measure.infinitePi_eq_pi]
    change (Measure.map res (Measure.map (movingWalkPath (x n) (B n) n)
      (natIidLaw ν : Measure (ℕ → ℕ)))) E = iidBlock ν k A
    rw [Measure.map_apply hres hE, Measure.map_apply (measurable_movingPath _ _ _) (hres hE),
      ← hπ, Measure.map_apply (by unfold proj; fun_prop) (Set.to_countable A).measurableSet]
    congr 1
    ext ω
    change δ < dist (sampledSquares hk (x n) (B n) (res (movingWalkPath (x n) (B n) n ω)) /
      (x n : ℝ)) _ ↔ _
    rw [sampledSquares_restrict ha' hk hn _ hB]
    rfl
  dsimp only
  rw [← hbridge, movingBridgeLaw_prefix_withDensity_of_ne_zero μ θ x hθ B ha n hpos hB,
    ← hwalk, withDensity_apply _ hE]
  exact (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hC y)).trans_eq
    (setLIntegral_const _ _)

private def reverseBridge {n m : ℕ} : WeightedBridge.Bridge n m ≃ WeightedBridge.Bridge n m where
  toFun p := ⟨fun i => p.val i.rev, (Equiv.sum_comp Fin.revPerm p.val).trans p.property⟩
  invFun p := ⟨fun i => p.val i.rev, (Equiv.sum_comp Fin.revPerm p.val).trans p.property⟩
  left_inv p := Subtype.ext (funext fun i => by simp)
  right_inv p := Subtype.ext (funext fun i => by simp)

private theorem map_reverseBridge {n m : ℕ} (w : ℕ → ℝ≥0)
    (hpos : 0 < WeightedBridge.normalizer w n m) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
    Measure.map reverseBridge (WeightedBridge.law w n m hpos).toMeasure =
      (WeightedBridge.law w n m hpos).toMeasure := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
  apply Measure.ext_of_singleton
  intro p
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton p)]
  have hpre : reverseBridge ⁻¹' {p} = {reverseBridge.symm p} := by
    ext q
    change reverseBridge q = p ↔ q = reverseBridge.symm p
    constructor
    · intro h
      rw [← h, Equiv.symm_apply_apply]
    · rintro rfl
      exact Equiv.apply_symm_apply _ _
  rw [hpre]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [WeightedBridge.law_apply, WeightedBridge.weight]
  congr 2
  exact Equiv.prod_comp Fin.revPerm (fun i => w (p.val i))

private theorem squareSum_twoBlocks {k r n : ℕ} (h : k + r = n) (p : Fin n → ℕ) :
    squaredIncrementSum p =
      squaredIncrementSum (fun i : Fin k => p (Fin.castLE (by omega) i)) +
      squaredIncrementSum (fun i : Fin r => p (Fin.castLE (by omega) i).rev) := by
  unfold squaredIncrementSum
  rw [← Equiv.sum_comp (finCongr h) (fun i => (p i : ℝ) ^ 2), Fin.sum_univ_add]
  congr 1
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  congr 3
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev,
    Fin.val_castLE]
  omega

private theorem bridge_twoBlocks_tail (μ : PMF ℕ) (θ : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (θ n * (j : ℝ)) * (μ j).toReal))
    (B : ℕ → ℝ) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) {k r n : ℕ}
    (hn : 0 < n) (hkr : k + r = n) (hk : k ≤ ⌊(a : ℝ) * n⌋₊)
    (hr : r ≤ ⌊(a : ℝ) * n⌋₊) (hB : B n ≠ 0)
    (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) {C : ℝ}
    (hC : ∀ y, movingPrefixDensity (movingStepLaw μ θ hθ) x B n a y ≤ C)
    (ε : ℝ) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
    (WeightedBridge.law (stepWeights μ) n (x n) hpos).toMeasure
      {p | ε < dist (squaredIncrementSum p.val / (x n : ℝ)) 1} ≤
      ENNReal.ofReal C *
        (iidBlock (movingStepLaw μ θ hθ n) k
          {u | ε / 2 < dist (squaredIncrementSum u / (x n : ℝ)) (1 / 2)} +
        iidBlock (movingStepLaw μ θ hθ n) r
          {u | ε / 2 < dist (squaredIncrementSum u / (x n : ℝ)) (1 / 2)}) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let W := (WeightedBridge.law (stepWeights μ) n (x n) hpos).toMeasure
  let left (p : WeightedBridge.Bridge n (x n)) :=
    squaredIncrementSum (fun i : Fin k => p.val (Fin.castLE (by omega) i)) / (x n : ℝ)
  let right (p : WeightedBridge.Bridge n (x n)) :=
    squaredIncrementSum (fun i : Fin r => p.val (Fin.castLE (by omega) i)) / (x n : ℝ)
  let A : Set (WeightedBridge.Bridge n (x n)) := {p | ε / 2 < dist (left p) (1 / 2)}
  let D : Set (WeightedBridge.Bridge n (x n)) := {p | ε / 2 < dist (right p) (1 / 2)}
  have hsub :
      {p : WeightedBridge.Bridge n (x n) | ε < dist (squaredIncrementSum p.val / (x n : ℝ)) 1}
        ⊆ A ∪ reverseBridge ⁻¹' D := by
    intro p hp
    change ε < dist (squaredIncrementSum p.val / (x n : ℝ)) 1 at hp
    change ε / 2 < dist (left p) (1 / 2) ∨ ε / 2 < dist (right (reverseBridge p)) (1 / 2)
    have hsplit : squaredIncrementSum p.val / (x n : ℝ) = left p + right (reverseBridge p) := by
      rw [squareSum_twoBlocks hkr, add_div]
      rfl
    rw [hsplit, show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num] at hp
    by_contra! h
    linarith [dist_add_add_le (left p) (right (reverseBridge p)) (1 / 2 : ℝ) (1 / 2 : ℝ)]
  have hreversal : W (reverseBridge ⁻¹' D) = W D := by
    have hD : MeasurableSet D := MeasurableSpace.measurableSet_top
    rw [← Measure.map_apply measurable_from_top hD]
    exact congrArg (fun M : Measure (WeightedBridge.Bridge n (x n)) => M D)
      (map_reverseBridge (stepWeights μ) hpos)
  calc
    _ ≤ W (A ∪ reverseBridge ⁻¹' D) := measure_mono hsub
    _ ≤ W A + W (reverseBridge ⁻¹' D) := measure_union_le _ _
    _ = W A + W D := by rw [hreversal]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (bridge_prefix_tail μ θ x hθ B ha hn hk (by omega) hB hpos hC _)
        (bridge_prefix_tail μ θ x hθ B ha hn hr (by omega) hB hpos hC _)

private noncomputable def halfBlock (n : ℕ) : ℕ := ⌊(1 / 2 : ℝ) * n⌋₊

private theorem halfBlock_le (n : ℕ) : halfBlock n ≤ n := by
  apply Nat.floor_le_of_le
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem halfBlock_ratio :
    Tendsto (fun n => (halfBlock n : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  (tendsto_nat_floor_mul_div_atTop (R := ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
    tendsto_natCast_atTop_atTop

private theorem remainingBlock_ratio :
    Tendsto (fun n => ((n - halfBlock n : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub halfBlock_ratio
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Nat.cast_sub (halfBlock_le n), sub_div, div_self (by exact_mod_cast hn.ne')]

private theorem halfBlock_le_prefix (n : ℕ) :
    halfBlock n ≤ ⌊((2 / 3 : ℝ≥0) : ℝ) * n⌋₊ := by
  apply Nat.floor_mono
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem remainingBlock_le_prefix {n : ℕ} (hn : 3 ≤ n) :
    n - halfBlock n ≤ ⌊((2 / 3 : ℝ≥0) : ℝ) * n⌋₊ := by
  have hl : (1 / 2 : ℝ) * n < (halfBlock n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hodd : n ≤ 2 * halfBlock n + 1 := by
    have hlt : n < 2 * halfBlock n + 2 := by
      exact_mod_cast (show (n : ℝ) < 2 * (halfBlock n : ℝ) + 2 by linarith)
    omega
  apply Nat.le_floor
  rw [Nat.cast_sub (halfBlock_le n)]
  push_cast
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have ho : (n : ℝ) ≤ 2 * (halfBlock n : ℝ) + 1 := by exact_mod_cast hodd
  linarith

private theorem normalized_block_mean (ν : ℕ → PMF ℕ) (x k : ℕ → ℕ)
    (hx : ∀ᶠ n in atTop, 0 < (x n : ℝ))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1 / 2)))
    (hm : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / n)
    (h₂ : Tendsto (fun n => stepRawMoment (ν n) 2 / stepMean (ν n)) atTop (𝓝 1)) :
    Tendsto (fun n => (k n : ℝ) * stepRawMoment (ν n) 2 / (x n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h := hk.mul h₂
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hx, hm, eventually_gt_atTop (0 : ℕ)] with n hxn hmn hn
  rw [hmn]
  field_simp

/-- Two half-blocks concentrate under endpoint conditioning in a matched small-endpoint row. -/
private theorem tendsto_bridgeSquares_of_match (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (θ n * (j : ℝ)) * (μ j).toReal))
    (hneg : ∀ n, θ n < 0) (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop, stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    (hpos : ∀ᶠ n in atTop, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n =>
      if hp : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) then
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law (stepWeights μ) n (x n) hp).toMeasure.real
          {p | ε < dist (squaredIncrementSum p.val / (x n : ℝ)) 1}
      else 0) atTop (𝓝 0) := by
  let ν := movingStepLaw μ θ hθ
  let B (n : ℕ) := Real.sqrt (x n : ℝ)
  let a : ℝ≥0 := 2 / 3
  have ha : a ∈ Ioo (0 : ℝ≥0) 1 := by constructor <;> norm_num [a]
  obtain ⟨C, hC⟩ := smallEndpointMovingPrefixDensity_bounded μ hμ0 hμ1 θ hθ x hx hxn hmatch ha
  have hxpos : ∀ᶠ n in atTop, 0 < (x n : ℝ) :=
    (hx.eventually_gt_atTop 0).mono fun _ hn => by exact_mod_cast hn
  have hmean : Tendsto (fun n => stepMean (ν n)) atTop (𝓝 0) :=
    hxn.congr' (hmatch.mono fun _ hn => hn.symm)
  have hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (ν n) := by
    filter_upwards [hxpos, hmatch, eventually_gt_atTop (0 : ℕ)] with n hp hm hn
    rw [hm]
    exact div_pos hp (by exact_mod_cast hn)
  have h₂ := tendsto_stepRawMoment_div_mean_tilted μ hμ0 hμ1 θ hθ hmean hmeanpos 2 (by decide)
  have h₄ := tendsto_stepRawMoment_div_mean_tilted μ hμ0 hμ1 θ hθ hmean hmeanpos 4 (by decide)
  have h4 : ∀ᶠ n in atTop, stepRawMoment (ν n) 4 ≤ 2 * ((x n : ℝ) / n) := by
    filter_upwards [h₄.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)), hmatch, hmeanpos]
      with n hlt hm hp
    exact hm ▸ (div_le_iff₀ hp).mp hlt.le
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hk := normalized_block_mean ν x halfBlock hxpos halfBlock_ratio hmatch h₂
  have hr := normalized_block_mean ν x (fun n => n - halfBlock n) hxpos
    remainingBlock_ratio hmatch h₂
  let U (n : ℕ) : ℝ := 8 / ((x n : ℝ) * δ ^ 2)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hx)
    have ht : Tendsto (fun n => (8 / δ ^ 2) * (x n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using h.const_mul (8 / δ ^ 2)
    refine ht.congr fun n => ?_
    dsimp [U]
    rw [div_mul_eq_div_mul_one_div]
    ring
  have hlim := (hU.add hU).const_mul (max C 0)
  rw [add_zero, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
  · split_ifs
    · exact measureReal_nonneg
    · exact le_rfl
  filter_upwards [hpos, hxpos, hC, h4, eventually_ge_atTop (3 : ℕ),
    Metric.tendsto_nhds.mp hk (δ / 2) (half_pos hδ),
    Metric.tendsto_nhds.mp hr (δ / 2) (half_pos hδ)] with n hp hxp hCn h4n hn hk2 hr2
  rw [dite_eq_left hp]
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  have hi := tilted_fourth_integrable μ (hneg n) (hθ n)
  have hbound := bridge_twoBlocks_tail μ θ x hθ B ha (by omega)
    (Nat.add_sub_of_le (halfBlock_le n)) (halfBlock_le_prefix n) (remainingBlock_le_prefix hn)
    (Real.sqrt_pos.mpr hxp).ne' hp (fun y => (hCn y).2) ε
  have hk' := iidSquare_normalized_tail (ν n) hi (halfBlock_le n) (by omega : 0 < n)
    (by exact_mod_cast hxp) h4n hδ hk2.le
  have hr' := iidSquare_normalized_tail (ν n) hi (Nat.sub_le n (halfBlock n))
    (by omega : 0 < n) (by exact_mod_cast hxp) h4n hδ hr2.le
  have he : ENNReal.ofReal C * (ENNReal.ofReal (U n) + ENNReal.ofReal (U n)) =
      ENNReal.ofReal (max C 0 * (U n + U n)) := by
    have hU₀ : 0 ≤ U n := by dsimp [U]; positivity
    rw [← ENNReal.ofReal_add hU₀ hU₀, ENNReal.ofReal_mul (le_max_right C 0),
      ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (show 0 ≤ ENNReal.ofReal C from zero_le)]
  have hadd := add_le_add hk' hr'
  have hmul := mul_le_mul_of_nonneg_left hadd (show 0 ≤ ENNReal.ofReal C from zero_le)
  have hle := hbound.trans (hmul.trans_eq he)
  have hh : 0 ≤ max C 0 * (U n + U n) := by
    apply mul_nonneg (le_max_right _ _)
    dsimp [U]
    positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hh)


end SmallEndpointSquares

/-- The raw uncentered square sum divided by `x n` tends to one in probability.
Unsupported rows are padded with probability zero. By
`eventually_smallEndpoint_normalizer_pos` they are finitely many, so the displayed probability
is the actual bridge probability eventually. Supported rows with `x n = 0` have ratio zero by
real division and are also finitely many. Eventual admissibility and divergence remove both
conventions from the limit. -/
theorem smallEndpointSquaredIncrementSum_tendsto (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (x : ℕ → ℕ)
    (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        if hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) then
          let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
          (WeightedBridge.law (stepWeights μ) n (x n) hpos).toMeasure.real
            {p | ε < dist (squaredIncrementSum p.val / (x n : ℝ)) 1}
        else 0)
      atTop (𝓝 0) := by
  obtain ⟨θ, hθ, hneg, hmatch⟩ := exists_smallEndpoint_matchingTilt μ hμ0 hμ1 x hx hxn
  exact SmallEndpointSquares.tendsto_bridgeSquares_of_match μ hμ0 hμ1 θ hθ hneg x hx hxn hmatch
    (eventually_smallEndpoint_normalizer_pos μ hμ0 hμ1 x hxn)

/-- For simply generated bridges with positive weights at zero and one, the raw uncentered
square sum divided by `x n` tends to one in probability. Here `hfinite` says that the weight
generating series has positive radius. The conclusion concerns the original weights `w`,
with tilt used only inside the proof. Unsupported rows contribute probability zero; eventual
admissibility makes them finitely many. Supported rows with `x n = 0` have ratio zero by real
division and are removed by divergence. The displayed probability is eventually the actual
bridge probability. -/
theorem smallEndpointWeightedSquaredIncrementSum_tendsto (w : ℕ → ℝ≥0)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    (hfinite : ∃ q : ℝ≥0, 0 < q ∧
      WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ⊤)
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        if hpos : 0 < WeightedBridge.normalizer w n (x n) then
          let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
          (WeightedBridge.law w n (x n) hpos).toMeasure.real
            {p | ε < dist (squaredIncrementSum p.val / (x n : ℝ)) 1}
        else 0)
      atTop (𝓝 0) := by
  obtain ⟨q, hq, hqtop⟩ := hfinite
  have hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0 := by
    intro hz
    have h := ENNReal.tsum_eq_zero.mp hz 0
    simp [WeightedBridge.tilt, hw0.ne'] at h
  let μ := normalizedTiltStepLaw w 1 q hq0 hqtop
  have hμ (j : ℕ) (hj : 0 < w j) : μ j ≠ 0 := by
    rw [show μ j = WeightedBridge.normalizedStepLaw (WeightedBridge.tilt w 1 q) hq0 hqtop j
      from rfl, WeightedBridge.normalizedStepLaw_apply]
    apply ENNReal.div_ne_zero.mpr
    exact ⟨ENNReal.coe_ne_zero.mpr (by simpa [WeightedBridge.tilt] using
      (mul_pos (pow_pos hq j) hj).ne'), hqtop⟩
  intro ε hε
  refine (smallEndpointSquaredIncrementSum_tendsto μ (hμ 0 hw0) (hμ 1 hw1) x hx hxn ε hε).congr ?_
  intro n
  have hp := normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one hq hq0 hqtop n (x n)
  by_cases hn : 0 < WeightedBridge.normalizer w n (x n)
  · rw [dite_eq_left hn, dite_eq_left (hp.2 hn)]
    let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
    exact congrArg (fun law : PMF (WeightedBridge.Bridge n (x n)) =>
      law.toMeasure.real {p | ε < dist (squaredIncrementSum p.val / (x n : ℝ)) 1})
      (weightedLaw_normalizedTilt w zero_lt_one hq hq0 hqtop n (x n) hn)
  · rw [dite_eq_right hn, dite_eq_right (fun h => hn (hp.1 h))]

end BGW.Probability.BridgeConvergence
