/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussian

/-!
# Fair-Bernoulli test for bulk Gaussian moving bridges

Two concrete witnesses feed the full theorem chain (triangular LLT, moving FCLT and bridge
assembly):
the tuned tilt `θ_n = 1/(n+1)` with endpoint `⌊n p_n⌋₊` (`lambda = 0`), and the critical tilt
`θ_n = c/√n` with fixed endpoint `⌊n/2⌋₊` (`lambda = -c/4`). Support, exponential moments, tilt
summability, moments, endpoint deviation and normalizer positivity are explicit lemmas; no density,
prefix or terminal hypothesis remains.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod
open BGW.Probability.WeightedBridge

/-! ### Concrete Bernoulli(1/2) test witnesses -/

/-- Fair Bernoulli on `{0,1} ⊂ ℕ`, with mass one-half at each point. -/
private noncomputable def bernoulliHalf : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

/-- Evaluation of the fair-Bernoulli point masses. -/
private theorem bernoulliHalf_apply (j : ℕ) :
    bernoulliHalf j = if j = 0 then 1 / 2 else if j = 1 then 1 / 2 else 0 := by
  cases j with
  | zero => simp [bernoulliHalf, PMF.map_apply, PMF.ofFintype_apply]
  | succ j =>
    cases j with
    | zero => simp [bernoulliHalf, PMF.map_apply, PMF.ofFintype_apply]
    | succ j => simp [bernoulliHalf, PMF.map_apply, PMF.ofFintype_apply]

private theorem bernoulliHalf_toReal (k : ℕ) :
    (bernoulliHalf k).toReal = if k < 2 then 1 / 2 else 0 := by
  rcases k with _ | _ | k
  · simp [bernoulliHalf, PMF.map_apply, tsum_fintype]
  · simp [bernoulliHalf, PMF.map_apply, tsum_fintype]
  · simp [bernoulliHalf, PMF.map_apply, tsum_fintype]

private theorem bernoulliHalf_tsum (f : ℕ → ℝ) :
    ∑' k : ℕ, f k * (bernoulliHalf k).toReal = (f 0 + f 1) / 2 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, bernoulliHalf_toReal]
    ring
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [bernoulliHalf_toReal, show ¬ k < 2 by omega]

private theorem bernoulliHalf_summable (f : ℕ → ℝ) :
    Summable (fun k : ℕ => f k * (bernoulliHalf k).toReal) := by
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  simp [bernoulliHalf_toReal, show ¬ k < 2 by omega]

/-- Both first-slice support atoms are positive. -/
private theorem bernoulliHalf_atoms : bernoulliHalf 0 ≠ 0 ∧ bernoulliHalf 1 ≠ 0 := by
  constructor <;> simp [bernoulliHalf_apply]

/-- Every real exponential tilt is summable for the finitely supported Bernoulli law. -/
private theorem bernoulliHalf_exponentialSummable (θ : ℝ) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (bernoulliHalf k).toReal) :=
  bernoulliHalf_summable _

/-- The finitely supported Bernoulli law has an exponential-moment neighborhood. -/
private theorem bernoulliHalf_exponentialMomentNeighborhood :
    ∃ η : ℝ, HasExponentialMomentNeighborhood bernoulliHalf η :=
  ⟨1, one_pos, fun θ _ => bernoulliHalf_exponentialSummable θ⟩

/-- Fair Bernoulli has mean `1/2` and variance `(1/2)^2`. -/
private theorem bernoulliHalf_moments :
    stepMean bernoulliHalf = 1 / 2 ∧ stepVariance bernoulliHalf = (1 / 2 : ℝ) ^ 2 := by
  have hm : stepMean bernoulliHalf = 1 / 2 := by
    rw [stepMean, bernoulliHalf_tsum (fun k => (k : ℝ))]
    norm_num
  refine ⟨hm, ?_⟩
  rw [stepVariance, hm, stepSecondMoment, bernoulliHalf_tsum (fun k => (k : ℝ) ^ 2)]
  norm_num

/-- The bridge with `m` initial unit steps followed by zero steps. -/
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

/-- Every Bernoulli bridge endpoint between zero and the path length has positive normalizer,
including `(n,m)=(0,0)`. -/
private theorem bernoulliHalf_normalizer_pos (n m : ℕ) (hm : m ≤ n) :
    0 < WeightedBridge.normalizer (stepWeights bernoulliHalf) n m := by
  let p : WeightedBridge.Bridge n m := ⟨unitBridgeVec n m, sum_unitBridgeVec hm⟩
  rw [WeightedBridge.normalizer]
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨p, Finset.mem_univ _, ?_⟩
  rw [WeightedBridge.weight]
  apply Finset.prod_pos
  intro i _
  apply ENNReal.toNNReal_pos
  · change bernoulliHalf (unitBridgeVec n m i) ≠ 0
    unfold unitBridgeVec
    split_ifs <;> simp [bernoulliHalf_apply]
  · exact PMF.apply_ne_top _ _

/-- Tilted Bernoulli mean `p(θ)=exp(θ)/(1+exp(θ))`, with proof-relevant summability made explicit.
-/
private theorem bernoulliHalf_tiltedStepMean (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (bernoulliHalf k).toReal)) :
    stepMean (tiltedStepLaw bernoulliHalf θ hθ) = Real.exp θ / (1 + Real.exp θ) := by
  have h := tsum_pow_tiltedStepLaw bernoulliHalf θ hθ 1
  simp only [pow_one] at h
  rw [stepMean, h, tiltMoment, tiltMoment]
  have h1 := bernoulliHalf_tsum (fun k => (k : ℝ) ^ 1 * Real.exp (θ * k))
  have h0 := bernoulliHalf_tsum (fun k => (k : ℝ) ^ 0 * Real.exp (θ * k))
  simp only [mul_assoc] at h1 h0
  rw [h1, h0]
  have hpos : 0 < 1 + Real.exp θ := by positivity
  field_simp
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_one, one_mul, Real.exp_zero, zero_add]
  ring

private theorem logistic_le_one (θ : ℝ) : Real.exp θ / (1 + Real.exp θ) ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith)

/-- The tuned moving tilt `θ_n=1/(n+1)`. -/
private noncomputable def bernoulliTunedTilt (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- The tuned tilt tends to zero. -/
private theorem bernoulliTunedTilt_tendsto : Tendsto bernoulliTunedTilt atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The tuned row mean is `p_n=exp(θ_n)/(1+exp(θ_n))`. -/
private noncomputable def bernoulliTunedRowMean (n : ℕ) : ℝ :=
  Real.exp (bernoulliTunedTilt n) / (1 + Real.exp (bernoulliTunedTilt n))

/-- The tuned endpoint `⌊n p_n⌋₊`, which equals `⌊n/2⌋₊` for this witness. -/
private noncomputable def bernoulliTunedEndpoint (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * bernoulliTunedRowMean n⌋₊

/-- The tuned endpoint lies between zero and `n`. -/
private theorem bernoulliTunedEndpoint_le (n : ℕ) : bernoulliTunedEndpoint n ≤ n := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) (logistic_le_one _)

/-- Positive normalizers for all tuned Bernoulli bridges, including `(0,0)`. -/
private theorem bernoulliTunedEndpoint_normalizer_pos (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights bernoulliHalf) n (bernoulliTunedEndpoint n) := by
  exact bernoulliHalf_normalizer_pos n _ (bernoulliTunedEndpoint_le n)

/-- The endpoint uses exactly the row mean supplied by exponential tilting under the same
summability proof needed by the generic theorem chain. -/
private theorem bernoulliTunedEndpoint_rowMean :
    ∀ n, stepMean (movingStepLaw bernoulliHalf bernoulliTunedTilt
      (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n)) n) =
      bernoulliTunedRowMean n := by
  intro n
  exact bernoulliHalf_tiltedStepMean (bernoulliTunedTilt n)
    (bernoulliHalf_exponentialSummable (bernoulliTunedTilt n))

/-- Rounding the tuned row-mean endpoint gives normalized endpoint deviation zero, hence `lambda=0`.
-/
private theorem bernoulliTunedEndpoint_deviation :
    Tendsto
      (fun n => ((bernoulliTunedEndpoint n : ℝ) - (n : ℝ) *
        stepMean (movingStepLaw bernoulliHalf bernoulliTunedTilt
          (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n)) n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => -(1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg
    simpa [Function.comp_def, one_div] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [bernoulliTunedEndpoint_rowMean, bernoulliTunedEndpoint, neg_div',
      div_le_div_iff_of_pos_right hsq]
    have hx : 0 ≤ (n : ℝ) * bernoulliTunedRowMean n := by
      unfold bernoulliTunedRowMean
      positivity
    linarith [Nat.lt_floor_add_one ((n : ℝ) * bernoulliTunedRowMean n)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [bernoulliTunedEndpoint_rowMean, bernoulliTunedEndpoint]
    apply div_nonpos_of_nonpos_of_nonneg _ hsq.le
    have hx : 0 ≤ (n : ℝ) * bernoulliTunedRowMean n := by
      unfold bernoulliTunedRowMean
      positivity
    linarith [Nat.floor_le hx]

/-- **Tuned narrow consumer.** Support, moments, tilt summability and convergence, endpoint
deviation and normalizer positivity are discharged by the preceding explicit Bernoulli lemmas. The
generic LLT, FCLT and assembly theorems therefore yield `bridgeD 1` with `σ=1/2`, `lambda=0`; no
analytical ratio, prefix or terminal hypothesis remains for the consumer. -/
private theorem bernoulliTuned_movingBridge_tendsto :
    (Tendsto (fun n => movingWalkLaw
      (movingStepLaw bernoulliHalf bernoulliTunedTilt
        (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n)))
      bernoulliTunedEndpoint (bulkNorm (1 / 2)) n) atTop
      (𝓝 ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map (driftPath 0)))) ∧
    Tendsto (fun n => movingBridgeLaw bernoulliHalf bernoulliTunedEndpoint
      (bulkNorm (1 / 2)) n (bernoulliTunedEndpoint_normalizer_pos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  constructor
  · have h := movingWalkLaw_tendsto bernoulliHalf bernoulliTunedTilt bernoulliTunedEndpoint
      bernoulliHalf_exponentialMomentNeighborhood bernoulliTunedTilt_tendsto
      (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n))
      (σ := 1 / 2) (by norm_num) bernoulliHalf_moments.2 bernoulliTunedEndpoint_deviation
    rw [zero_div] at h
    exact h
  · exact bulkMovingBridge_tendsto bernoulliHalf bernoulliTunedTilt bernoulliTunedEndpoint
      bernoulliHalf_atoms.1 bernoulliHalf_atoms.2 bernoulliHalf_exponentialMomentNeighborhood
      bernoulliTunedTilt_tendsto
      (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n))
      (σ := 1 / 2) (by norm_num) bernoulliHalf_moments.2 bernoulliTunedEndpoint_deviation
      bernoulliTunedEndpoint_normalizer_pos

/-- The critical moving tilt `θ_n=c/√n`; at `n=0` Lean's totalized division gives zero. -/
private noncomputable def bernoulliDriftTilt (c : ℝ) (n : ℕ) : ℝ :=
  c / Real.sqrt (n : ℝ)

/-- The critical tilt tends to zero for every fixed `c`. -/
private theorem bernoulliDriftTilt_tendsto (c : ℝ) :
    Tendsto (bernoulliDriftTilt c) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => c / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop c
  exact h

/-- The fixed endpoint `m_n=⌊n mean μ⌋₊` used in the nonzero-drift witness. -/
private noncomputable def bernoulliCriticalEndpoint (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * stepMean bernoulliHalf⌋₊

/-- The critical endpoint is between zero and `n`. -/
private theorem bernoulliCriticalEndpoint_le (n : ℕ) : bernoulliCriticalEndpoint n ≤ n := by
  apply Nat.floor_le_of_le
  rw [bernoulliHalf_moments.1]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num)

/-- Positive normalizers for all critical Bernoulli bridges, including `(0,0)`. -/
private theorem bernoulliCriticalEndpoint_normalizer_pos (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights bernoulliHalf) n (bernoulliCriticalEndpoint n) := by
  exact bernoulliHalf_normalizer_pos n _ (bernoulliCriticalEndpoint_le n)

/-- The tilted Bernoulli mean `p(θ)=exp(θ)/(1+exp(θ))` has derivative `1/4` at zero. -/
private theorem hasDerivAt_logistic :
    HasDerivAt (fun θ : ℝ => Real.exp θ / (1 + Real.exp θ)) (1 / 4) 0 := by
  have h := (Real.hasDerivAt_exp 0).div ((Real.hasDerivAt_exp 0).const_add 1)
    (by positivity : (1 + Real.exp 0) ≠ 0)
  convert h using 1
  simp only [Real.exp_zero]
  norm_num

/-- Along the critical tilt, `√n (p(θ_n) - 1/2) → c/4`. -/
private theorem tendsto_sqrt_mul_logistic_sub (c : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt n * (Real.exp (bernoulliDriftTilt c n) /
      (1 + Real.exp (bernoulliDriftTilt c n)) - 1 / 2)) atTop (𝓝 (c / 4)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine tendsto_const_nhds.congr fun n => ?_
    simp only [bernoulliDriftTilt, zero_div, Real.exp_zero]
    norm_num
  · have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_logistic
    have hθ : Tendsto (bernoulliDriftTilt c) atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨bernoulliDriftTilt_tendsto c, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      exact div_ne_zero hc hs.ne'
    have h := (hslope.comp hθ).const_mul c
    rw [show c * (1 / 4) = c / 4 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    simp only [Function.comp_apply, zero_add, smul_eq_mul, bernoulliDriftTilt, Real.exp_zero]
    field_simp
    ring

/-- The critical row-to-mean deviation tends to `lambda=-cσ²=-c/4`. -/
private theorem bernoulliCriticalEndpoint_deviation (c : ℝ) :
    Tendsto
      (fun n => ((bernoulliCriticalEndpoint n : ℝ) - (n : ℝ) *
        stepMean (movingStepLaw bernoulliHalf (bernoulliDriftTilt c)
          (fun n => bernoulliHalf_exponentialSummable (bernoulliDriftTilt c n)) n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 (-c * (1 / 2 : ℝ) ^ 2)) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hfl : Tendsto (fun n : ℕ => ((⌊(n : ℝ) * (1 / 2)⌋₊ : ℝ) - n * (1 / 2)) *
      (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) _ hinv
    intro n
    have hx : (0 : ℝ) ≤ n * (1 / 2) := by positivity
    have h1 := Nat.floor_le hx
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * (1 / 2))
    have hF : |(⌊(n : ℝ) * (1 / 2)⌋₊ : ℝ) - n * (1 / 2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) hF
  have h := hfl.sub (tendsto_sqrt_mul_logistic_sub c)
  rw [show -c * (1 / 2 : ℝ) ^ 2 = 0 - c / 4 by ring]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  have hnsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hnR.le).symm
  have hmean : stepMean (movingStepLaw bernoulliHalf (bernoulliDriftTilt c)
      (fun n => bernoulliHalf_exponentialSummable (bernoulliDriftTilt c n)) n) =
      Real.exp (bernoulliDriftTilt c n) / (1 + Real.exp (bernoulliDriftTilt c n)) :=
    bernoulliHalf_tiltedStepMean _ _
  rw [hmean, bernoulliCriticalEndpoint, bernoulliHalf_moments.1]
  set F : ℝ := ((⌊(n : ℝ) * (1 / 2)⌋₊ : ℕ) : ℝ) with hF
  set p := Real.exp (bernoulliDriftTilt c n) / (1 + Real.exp (bernoulliDriftTilt c n)) with hp
  set s := Real.sqrt (n : ℝ) with hs_def
  rw [hnsq]
  field_simp
  ring

/-- **Nonzero-drift narrow consumer.** The same explicit support, summability, moment and normalizer
lemmas, together with critical tilt convergence and the proved endpoint limit `lambda=-c/4`, feed
the generic LLT, FCLT and assembly chain. The unconditioned process is `W_t + (c/2) t`; `−c/2` is
the parameter passed to `driftPath`, while the bridge target remains standard. -/
private theorem bernoulliCritical_movingBridge_tendsto (c : ℝ) :
    (Tendsto (fun n => movingWalkLaw
      (movingStepLaw bernoulliHalf (bernoulliDriftTilt c)
        (fun n => bernoulliHalf_exponentialSummable (bernoulliDriftTilt c n)))
      bernoulliCriticalEndpoint (bulkNorm (1 / 2)) n) atTop
      (𝓝 ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map (driftPath (-c / 2))))) ∧
    Tendsto (fun n => movingBridgeLaw bernoulliHalf bernoulliCriticalEndpoint
      (bulkNorm (1 / 2)) n (bernoulliCriticalEndpoint_normalizer_pos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  constructor
  · have h := movingWalkLaw_tendsto bernoulliHalf (bernoulliDriftTilt c) bernoulliCriticalEndpoint
      bernoulliHalf_exponentialMomentNeighborhood (bernoulliDriftTilt_tendsto c)
      (fun n => bernoulliHalf_exponentialSummable (bernoulliDriftTilt c n))
      (σ := 1 / 2) (by norm_num) bernoulliHalf_moments.2 (bernoulliCriticalEndpoint_deviation c)
    rw [show -c * (1 / 2 : ℝ) ^ 2 / (1 / 2) = -c / 2 by ring] at h
    exact h
  · exact bulkMovingBridge_tendsto bernoulliHalf (bernoulliDriftTilt c) bernoulliCriticalEndpoint
      bernoulliHalf_atoms.1 bernoulliHalf_atoms.2 bernoulliHalf_exponentialMomentNeighborhood
      (bernoulliDriftTilt_tendsto c)
      (fun n => bernoulliHalf_exponentialSummable (bernoulliDriftTilt c n))
      (σ := 1 / 2) (by norm_num) bernoulliHalf_moments.2 (bernoulliCriticalEndpoint_deviation c)
      bernoulliCriticalEndpoint_normalizer_pos

/-- The row-wise variance norming on the tuned witness: again no analytic hypothesis remains. -/
example :
    Tendsto (fun n => movingBridgeLaw bernoulliHalf bernoulliTunedEndpoint
      (fun k => bulkNorm (Real.sqrt (stepVariance (movingStepLaw bernoulliHalf bernoulliTunedTilt
        (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n)) k))) k) n
      (bernoulliTunedEndpoint_normalizer_pos n))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) :=
  bulkMovingBridge_tendsto_movingVariance bernoulliHalf bernoulliTunedTilt bernoulliTunedEndpoint
    bernoulliHalf_atoms.1 bernoulliHalf_atoms.2 bernoulliHalf_exponentialMomentNeighborhood
    bernoulliTunedTilt_tendsto (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n))
    (σ := 1 / 2) (by norm_num) bernoulliHalf_moments.2 bernoulliTunedEndpoint_deviation
    bernoulliTunedEndpoint_normalizer_pos

end BGW.Probability.BridgeConvergence
