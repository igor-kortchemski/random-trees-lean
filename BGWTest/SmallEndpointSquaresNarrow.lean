/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares

/-!
# Small-endpoint square sums for Bernoulli and constant weights

The fixtures test tilt matching, admissibility, and square-sum probabilities, including small
supported rows and the totalization on unsupported rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

private abbrev endpoint (n : ℕ) : ℕ := Nat.sqrt n

private noncomputable def targetMean (n : ℕ) : ℝ := (endpoint n : ℝ) / (n : ℝ)

private theorem endpoint_atTop : Tendsto endpoint atTop atTop := by
  refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k * k, fun n hn => ?_⟩
  exact Nat.le_sqrt.2 hn

private theorem targetMean_zero : Tendsto targetMean atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold targetMean; positivity) ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  change (endpoint n : ℝ) / (n : ℝ) ≤ (Real.sqrt (n : ℝ))⁻¹
  calc
    _ ≤ Real.sqrt (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt hn'.le
    _ = _ := by field_simp [hs.ne', hn'.ne']; exact Real.sq_sqrt hn'.le

private noncomputable def fair : PMF ℕ :=
  (PMF.ofFintype (fun _ : Bool => (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

private theorem fair_zero : fair 0 = 1 / 2 := by simp [fair, PMF.map_apply]

private theorem fair_one : fair 1 = 1 / 2 := by simp [fair, PMF.map_apply]

private theorem fair_zero_ne : fair 0 ≠ 0 := by simp [fair_zero]

private theorem fair_one_ne : fair 1 ≠ 0 := by simp [fair_one]

private theorem fair_off {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 1) : fair k = 0 := by
  simp [fair, PMF.map_apply, h0, h1]

private theorem fair_summable (θ : ℝ) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (fair k).toReal) := by
  apply summable_of_ne_finset_zero (s := {0, 1})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [fair_off hk.1 hk.2]

private theorem eligible_fair :
    ∀ᶠ n in atTop, 0 < WeightedBridge.normalizer (stepWeights fair) n (endpoint n) :=
  eventually_smallEndpoint_normalizer_pos fair fair_zero_ne fair_one_ne endpoint targetMean_zero

example :
    ∃ (θ : ℕ → ℝ)
      (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (fair k).toReal)),
      (∀ n, θ n < 0) ∧ ∀ᶠ n in atTop, stepMean (movingStepLaw fair θ hθ n) = targetMean n :=
  exists_smallEndpoint_matchingTilt fair fair_zero_ne fair_one_ne endpoint
    endpoint_atTop targetMean_zero

example (n : ℕ) (hm : 0 < targetMean n) (hm' : targetMean n < 1 / 2) :
    let θ := Real.log (targetMean n / (1 - targetMean n))
    θ < 0 ∧ stepMean (tiltedStepLaw fair θ (fair_summable θ)) = targetMean n := by
  let m := targetMean n
  let θ := Real.log (m / (1 - m))
  have hd : 0 < 1 - m := by linarith
  have hq : 0 < m / (1 - m) := div_pos hm hd
  refine ⟨Real.log_neg hq ((div_lt_one hd).2 (by linarith)), ?_⟩
  have hexp : Real.exp θ = m / (1 - m) := Real.exp_log hq
  have hterms {f : ℕ → ℝ} (hf : ∀ k, k ≠ 0 → k ≠ 1 → f k = 0) :
      ∑' k, f k = f 0 + f 1 := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hf k hk.1 hk.2
  have hmass : tiltMass fair θ = (1 + Real.exp θ) / 2 := by
    rw [tiltMass, hterms]
    · simp [fair_zero, fair_one]
      ring
    · intro k h0 h1
      simp [fair_off h0 h1]
  change stepMean (tiltedStepLaw fair θ (fair_summable θ)) = m
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, hmass, hterms]
  · simp [fair_one, hexp]
    field_simp
    ring
  · intro k h0 h1
    simp [fair_off h0 h1]

private noncomputable def squareTail (w : ℕ → ℝ≥0) (n m : ℕ) (ε : ℝ) : ℝ :=
  if hp : 0 < WeightedBridge.normalizer w n m then
    let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
    (WeightedBridge.law w n m hp).toMeasure.real
      {p | ε < dist (squaredIncrementSum p.val / (m : ℝ)) 1}
  else 0

example (ε : ℝ) :
    ∀ᶠ n in atTop, ∃ hp : 0 < WeightedBridge.normalizer (stepWeights fair) n (endpoint n),
      squareTail (stepWeights fair) n (endpoint n) ε =
        let _ : MeasurableSpace (WeightedBridge.Bridge n (endpoint n)) := ⊤
        (WeightedBridge.law (stepWeights fair) n (endpoint n) hp).toMeasure.real
          {p | ε < dist (squaredIncrementSum p.val / (endpoint n : ℝ)) 1} := by
  filter_upwards [eligible_fair] with n hn
  exact ⟨hn, dite_eq_left hn⟩

example (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => squareTail (stepWeights fair) n (endpoint n) ε) atTop (𝓝 0) :=
  smallEndpointSquaredIncrementSum_tendsto fair fair_zero_ne fair_one_ne endpoint
    endpoint_atTop targetMean_zero ε hε

private theorem stepWeights_pos {k : ℕ} (hk : fair k ≠ 0) : 0 < stepWeights fair k :=
  ENNReal.toNNReal_pos hk (PMF.apply_ne_top _ _)

example (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => squareTail (stepWeights fair) n (endpoint n) ε) atTop (𝓝 0) := by
  apply smallEndpointWeightedSquaredIncrementSum_tendsto
    (stepWeights fair) (stepWeights_pos fair_zero_ne) (stepWeights_pos fair_one_ne)
    _ endpoint endpoint_atTop targetMean_zero ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  simp [WeightedBridge.stepTotalMass, WeightedBridge.tilt, stepWeights, ENNReal.coe_toNNReal,
    PMF.apply_ne_top, fair.tsum_coe]

private theorem fair_word {n m : ℕ} (p : WeightedBridge.Bridge n m)
    (hp : 0 < WeightedBridge.weight (stepWeights fair) p) (i : Fin n) :
    p.val i = 0 ∨ p.val i = 1 := by
  by_contra! hi
  have hz : stepWeights fair (p.val i) = 0 := by
    simp [stepWeights, fair_off hi.1 hi.2]
  exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz)

example {n m : ℕ} (p : WeightedBridge.Bridge n m)
    (hp : 0 < WeightedBridge.weight (stepWeights fair) p) :
    squaredIncrementSum p.val = (m : ℝ) := by
  unfold squaredIncrementSum
  calc
    _ = ∑ i, (p.val i : ℝ) := by
      exact Finset.sum_congr rfl fun i _ => by rcases fair_word p hp i with h | h <;> simp [h]
    _ = (m : ℝ) := by rw [← Nat.cast_sum, p.property]

private def pairBridge {m : ℕ} (j : ℕ) (hj : j ≤ m) : WeightedBridge.Bridge 2 m :=
  ⟨![j, m - j], by simp [Fin.sum_univ_two, Nat.add_sub_of_le hj]⟩

private theorem eq_pairBridge {m : ℕ} (p : WeightedBridge.Bridge 2 m) :
    p = pairBridge (p.val 0) (WeightedBridge.step_le p 0) := by
  have hs := p.property
  rw [Fin.sum_univ_two] at hs
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · change p.val 1 = m - p.val 0
    omega

example (p : WeightedBridge.Bridge 2 1) :
    p = pairBridge 0 (by decide) ∨ p = pairBridge 1 (by decide) := by
  have h := WeightedBridge.step_le p 0
  rcases Nat.eq_zero_or_pos (p.val 0) with hp | hp
  · exact Or.inl (by simpa [hp] using eq_pairBridge p)
  · have hp' : p.val 0 = 1 := by omega
    exact Or.inr (by simpa [hp'] using eq_pairBridge p)

example :
    0 < WeightedBridge.weight (stepWeights fair) (pairBridge 0 (by decide : 0 ≤ 1)) ∧
      0 < WeightedBridge.weight (stepWeights fair) (pairBridge 1 (by decide : 1 ≤ 1)) := by
  constructor <;> apply Finset.prod_pos <;> intro i _ <;> fin_cases i
  all_goals first | exact stepWeights_pos fair_zero_ne | exact stepWeights_pos fair_one_ne

private def constantWeights : ℕ → ℝ≥0 := fun _ => 1

private theorem constantFinite :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt constantWeights 1 (1 / 2)) ≠ ⊤ := by
  have hq : ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) < 1 := by
    exact_mod_cast (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  rw [WeightedBridge.stepTotalMass]
  simp only [WeightedBridge.tilt, one_mul, constantWeights, mul_one, ENNReal.coe_pow]
  exact (tsum_geometric_lt_top.mpr hq).ne

private theorem normalizer_constant_pos {n m : ℕ} (hn : 0 < n) :
    0 < WeightedBridge.normalizer constantWeights n m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let p : WeightedBridge.Bridge (k + 1) m :=
    ⟨Fin.cons m (fun _ => 0), by simp [Fin.sum_univ_succ]⟩
  unfold WeightedBridge.normalizer
  exact Finset.sum_pos' (fun _ _ => zero_le) ⟨p, Finset.mem_univ _, by
    simp [WeightedBridge.weight, constantWeights]⟩

example : ∀ᶠ n in atTop, 0 < WeightedBridge.normalizer constantWeights n (endpoint n) :=
  (eventually_gt_atTop (0 : ℕ)).mono fun _ hn => normalizer_constant_pos hn

example (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => squareTail constantWeights n (endpoint n) ε) atTop (𝓝 0) :=
  smallEndpointWeightedSquaredIncrementSum_tendsto constantWeights zero_lt_one zero_lt_one
    ⟨1 / 2, by norm_num, constantFinite⟩ endpoint endpoint_atTop targetMean_zero ε hε

private noncomputable def p02 : WeightedBridge.Bridge 2 2 := pairBridge 0 (by decide)
private noncomputable def p11 : WeightedBridge.Bridge 2 2 := pairBridge 1 (by decide)
private noncomputable def p20 : WeightedBridge.Bridge 2 2 := pairBridge 2 (by decide)

private theorem pair_exhaustive (p : WeightedBridge.Bridge 2 2) :
    p = p02 ∨ p = p11 ∨ p = p20 := by
  have hp := WeightedBridge.step_le p 0
  interval_cases h : p.val 0
  · exact Or.inl (by simpa [p02, h] using eq_pairBridge p)
  · exact Or.inr (Or.inl (by simpa [p11, h] using eq_pairBridge p))
  · exact Or.inr (Or.inr (by simpa [p20, h] using eq_pairBridge p))

private theorem p02_ne_p11 : p02 ≠ p11 := by
  intro h
  have h' := congrArg (fun p : WeightedBridge.Bridge 2 2 => p.val 0) h
  change (0 : ℕ) = 1 at h'
  omega

private theorem p02_ne_p20 : p02 ≠ p20 := by
  intro h
  have h' := congrArg (fun p : WeightedBridge.Bridge 2 2 => p.val 0) h
  change (0 : ℕ) = 2 at h'
  omega

private theorem p11_ne_p20 : p11 ≠ p20 := by
  intro h
  have h' := congrArg (fun p : WeightedBridge.Bridge 2 2 => p.val 0) h
  change (1 : ℕ) = 2 at h'
  omega

example : squareTail constantWeights 2 2 (1 / 2) = 2 / 3 := by
  classical
  rw [squareTail, dite_eq_left (normalizer_constant_pos (by decide))]
  let _ : MeasurableSpace (WeightedBridge.Bridge 2 2) := ⊤
  have hUniv : (Finset.univ : Finset (WeightedBridge.Bridge 2 2)) = {p02, p11, p20} := by
    ext p
    simpa using pair_exhaustive p
  have hnorm : WeightedBridge.normalizer constantWeights 2 2 = 3 := by
    rw [WeightedBridge.normalizer, hUniv]
    norm_num [WeightedBridge.weight, constantWeights, p02_ne_p11, p02_ne_p20, p11_ne_p20]
  let E : Set (WeightedBridge.Bridge 2 2) :=
    {p | (1 / 2 : ℝ) < dist (squaredIncrementSum p.val / ((2 : ℕ) : ℝ)) 1}
  change ((WeightedBridge.law constantWeights 2 2 _).toMeasure E).toReal = 2 / 3
  have hE : E = ↑({p02, p20} : Finset (WeightedBridge.Bridge 2 2)) := by
    ext p
    have hmem : p ∈ E ↔ (1 / 2 : ℝ) <
        dist (squaredIncrementSum p.val / ((2 : ℕ) : ℝ)) 1 := Iff.rfl
    rw [hmem]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases pair_exhaustive p with rfl | rfl | rfl
    · norm_num [Fin.sum_univ_two, squaredIncrementSum, Real.dist_eq, p02, pairBridge]
      exact Or.inl rfl
    · simp only [p02_ne_p11.symm, p11_ne_p20, or_false]
      norm_num [Fin.sum_univ_two, squaredIncrementSum, Real.dist_eq, p11, pairBridge]
    · norm_num [Fin.sum_univ_two, squaredIncrementSum, Real.dist_eq, p20, pairBridge]
      exact Or.inr rfl
  rw [hE, PMF.toMeasure_apply_finset,
    Finset.sum_insert (by simpa using p02_ne_p20), Finset.sum_singleton]
  norm_num [WeightedBridge.law_apply, WeightedBridge.weight, constantWeights, hnorm,
    ← ENNReal.coe_add, ENNReal.coe_toReal]
  have h3 : (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  norm_num [ENNReal.toReal_add h3 h3]

example (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    squareTail (stepWeights fair) 0 0 ε = 1 := by
  have hp : 0 < WeightedBridge.normalizer (stepWeights fair) 0 0 := by
    let p : WeightedBridge.Bridge 0 0 := ⟨Fin.elim0, by simp⟩
    unfold WeightedBridge.normalizer
    exact Finset.sum_pos' (fun _ _ => zero_le) ⟨p, Finset.mem_univ _, by
      simp [WeightedBridge.weight]⟩
  rw [squareTail, dite_eq_left hp]
  let _ : MeasurableSpace (WeightedBridge.Bridge 0 0) := ⊤
  let E : Set (WeightedBridge.Bridge 0 0) :=
    {p | ε < dist (squaredIncrementSum p.val / ((0 : ℕ) : ℝ)) 1}
  change (WeightedBridge.law (stepWeights fair) 0 0 hp).toMeasure.real E = 1
  have hE : E = univ := by
    ext p
    simp [E, Real.dist_eq, hε.2]
  rw [hE]
  simp [measureReal_def]

example (m : ℕ) (hm : 0 < m) (ε : ℝ) : squareTail (stepWeights fair) 0 m ε = 0 := by
  let _ : IsEmpty (WeightedBridge.Bridge 0 m) :=
    ⟨fun p => hm.ne' (by simpa using p.property.symm)⟩
  rw [squareTail, dite_eq_right]
  simp [WeightedBridge.normalizer]

example {n m : ℕ} (hm : n < m) (ε : ℝ) : squareTail (stepWeights fair) n m ε = 0 := by
  rw [squareTail, dite_eq_right]
  suffices hh : WeightedBridge.normalizer (stepWeights fair) n m = 0 by simp [hh]
  apply Finset.sum_eq_zero
  intro p _
  by_contra! hp
  have hs : (∑ i, p.val i) ≤ n := by
    calc
      _ ≤ ∑ _ : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro i _
        rcases fair_word p (pos_iff_ne_zero.mpr hp) i with hi | hi <;> simp [hi]
      _ = n := by simp
  exact hm.not_ge (p.property ▸ hs)

example (n : ℕ) : endpoint n ≤ n := Nat.sqrt_le_self n

example (x : ℕ → ℕ) (K : ℕ) (hx : ∀ n, x n ≤ K) : ¬ Tendsto x atTop atTop := by
  intro h
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop K).exists
  exact hn.not_ge (hx n)

example : ¬ Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  intro h
  have hn := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hf : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (n : ℝ) = 1 :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hpos => div_self (by exact_mod_cast hpos.ne')
  obtain ⟨n, hlt, heq⟩ := (hn.and hf).exists
  exact (lt_irrefl (1 : ℝ)) (heq ▸ hlt)

example : (PMF.pure (0 : ℕ)) 1 = 0 := by simp [PMF.pure_apply]

example : (PMF.pure (1 : ℕ)) 0 = 0 := by simp [PMF.pure_apply]

private noncomputable def evenLaw : PMF ℕ := fair.map (fun k => 2 * k)

private theorem evenLaw_off {k : ℕ} (h0 : k ≠ 0) (h2 : k ≠ 2) : evenLaw k = 0 := by
  rw [evenLaw, PMF.map_apply]
  calc
    _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
      apply tsum_congr
      intro i
      by_cases hi0 : i = 0
      · simp [hi0, h0]
      by_cases hi1 : i = 1
      · simp [hi1, h2]
      simp [fair_off hi0 hi1]
    _ = 0 := tsum_zero

example {n m : ℕ} (hm : 0 < m) (p : WeightedBridge.Bridge n m)
    (hp : 0 < WeightedBridge.weight (stepWeights evenLaw) p) :
    squaredIncrementSum p.val / (m : ℝ) = 2 := by
  have he (i : Fin n) : (p.val i : ℝ) ^ 2 = 2 * (p.val i : ℝ) := by
    by_cases h0 : p.val i = 0
    · simp [h0]
    have h2 : p.val i = 2 := by
      by_contra h2
      have hz : stepWeights evenLaw (p.val i) = 0 := by
        simp [stepWeights, evenLaw_off h0 h2]
      exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    norm_num [h2]
  have hsum : squaredIncrementSum p.val = 2 * (m : ℝ) := by
    unfold squaredIncrementSum
    simp_rw [he, ← Finset.mul_sum, ← Nat.cast_sum, p.property]
  rw [hsum, mul_div_cancel_right₀ _ (by exact_mod_cast hm.ne')]

end BGW.Probability.BridgeConvergence
