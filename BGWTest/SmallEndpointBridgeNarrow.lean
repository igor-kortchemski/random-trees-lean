/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge

/-!
# Narrow checks for small-endpoint Brownian bridges

The fair Bernoulli and polynomial-tail fixtures exercise the small-endpoint interfaces without
any bulk hypotheses. The residual argument uses rounded absolute integer endpoints.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD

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

private theorem targetMean_pos {n : ℕ} (hn : 1 ≤ n) : 0 < targetMean n :=
  div_pos (by exact_mod_cast (Nat.le_sqrt.2 (by simpa using hn) : 1 ≤ endpoint n))
    (by exact_mod_cast hn)

private theorem targetMean_lt_one {n : ℕ} (hn : 2 ≤ n) : targetMean n < 1 := by
  apply (div_lt_one (by exact_mod_cast (show 0 < n by omega))).2
  exact_mod_cast Nat.sqrt_lt.2 (show n < n * n by nlinarith)
private noncomputable def fair : PMF ℕ :=
  (PMF.ofFintype (fun _ : Bool => (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

private theorem fair_zero : fair 0 = 1 / 2 := by simp [fair, PMF.map_apply]
private theorem fair_one : fair 1 = 1 / 2 := by simp [fair, PMF.map_apply]

private theorem fair_off {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 1) : fair k = 0 := by
  simp [fair, PMF.map_apply, h0, h1]

private theorem tsum_two_atoms {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [T2Space E] {f : ℕ → E} (hf : ∀ k, k ≠ 0 → k ≠ 1 → f k = 0) :
    ∑' k, f k = f 0 + f 1 := by
  rw [tsum_eq_sum (s := {0, 1})]
  · simp
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2

private theorem fair_summable (θ : ℝ) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (fair k).toReal) := by
  apply summable_of_ne_finset_zero (s := {0, 1})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [fair_off hk.1 hk.2]

private noncomputable def logistic (n : ℕ) : ℝ :=
  Real.log (targetMean n / (1 - targetMean n))

private noncomputable abbrev fairRow :=
  movingStepLaw fair logistic (fun n => fair_summable (logistic n))

private theorem fair_mass (θ : ℝ) : tiltMass fair θ = (1 + Real.exp θ) / 2 := by
  rw [tiltMass, tsum_two_atoms]
  · simp [fair_zero, fair_one]
    ring
  · intro k h0 h1
    simp [fair_off h0 h1]

private theorem fairRow_off (n : ℕ) {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (fairRow n k).toReal = 0 := by
  change (tiltedStepLaw fair (logistic n) (fair_summable _) k).toReal = 0
  rw [tiltedStepLaw_apply_toReal]
  simp [fair_off h0 h1]

private theorem fairRow_atoms {n : ℕ} (hn : 2 ≤ n) :
    (fairRow n 0).toReal = 1 - targetMean n ∧ (fairRow n 1).toReal = targetMean n := by
  have hm := targetMean_pos (show 1 ≤ n by omega)
  have h₁ : 0 < 1 - targetMean n := sub_pos.mpr (targetMean_lt_one hn)
  have hexp : Real.exp (logistic n) = targetMean n / (1 - targetMean n) :=
    Real.exp_log (div_pos hm h₁)
  have hden : 1 + targetMean n / (1 - targetMean n) = 1 / (1 - targetMean n) := by
    field_simp
    ring
  change (tiltedStepLaw fair (logistic n) (fair_summable _) 0).toReal = _ ∧
    (tiltedStepLaw fair (logistic n) (fair_summable _) 1).toReal = _
  rw [tiltedStepLaw_apply_toReal, tiltedStepLaw_apply_toReal, fair_mass]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, Real.exp_zero, one_mul, mul_one,
    fair_zero, fair_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    hexp, hden]
  constructor <;> field_simp

private theorem fairRow_raw {n p : ℕ} (hn : 2 ≤ n) (hp : 0 < p) :
    stepRawMoment (fairRow n) p = targetMean n := by
  rw [stepRawMoment, tsum_two_atoms]
  · simp [zero_pow hp.ne', (fairRow_atoms hn).2]
  · intro k h0 h1
    simp [fairRow_off n h0 h1]

private theorem fairRow_mean {n : ℕ} (hn : 2 ≤ n) :
    stepMean (fairRow n) = targetMean n := by
  rw [← stepRawMoment_one]
  exact fairRow_raw hn (by decide)

private theorem fair_match : ∀ᶠ n in atTop, stepMean (fairRow n) = targetMean n :=
  (eventually_ge_atTop 2).mono fun _ hn => fairRow_mean hn

private theorem fair_zero_ne : fair 0 ≠ 0 := by rw [fair_zero]; norm_num
private theorem fair_one_ne : fair 1 ≠ 0 := by rw [fair_one]; norm_num

private noncomputable def zetaTerm (p k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ p

private noncomputable def zeta (p : ℕ) : ℝ := ∑' k, zetaTerm p k

private theorem zetaTerm_summable {p : ℕ} (hp : 2 ≤ p) : Summable (zetaTerm p) := by
  have hterm (k : ℕ) : zetaTerm p k ≤
      2 * (1 / ((k : ℝ) + 1) - 1 / ((↑(k + 1) : ℝ) + 1)) := by
    let a : ℝ := (k : ℝ) + 1
    have ha : 1 ≤ a := by
      dsimp [a]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha0 : 0 < a := by linarith
    simp only [Nat.cast_add, Nat.cast_one]
    change 1 / a ^ p ≤ 2 * (1 / a - 1 / (a + 1))
    calc
      _ ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ ha hp)
      _ ≤ _ := by
        have h : 0 < a + 1 := by positivity
        field_simp
        nlinarith
  refine summable_of_sum_range_le (c := 2) (fun k => by unfold zetaTerm; positivity) fun n => ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n,
        2 * (1 / ((k : ℝ) + 1) - 1 / ((↑(k + 1) : ℝ) + 1)) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ ≤ 2 := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      norm_num
      have h : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith

private theorem zeta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < zeta p := by
  have h := (zetaTerm_summable hp).le_tsum 0 (fun k _ => by unfold zetaTerm; positivity)
  have h0 : 1 ≤ zeta p := by simpa [zetaTerm, zeta] using h
  exact zero_lt_one.trans_le h0

private noncomputable def tailMass (k : ℕ) : ℝ := zetaTerm 4 k / zeta 4

private theorem tailMass_pos (k : ℕ) : 0 < tailMass k := by
  unfold tailMass zetaTerm
  exact div_pos (by positivity) (zeta_pos (by decide))

private theorem tailMass_summable : Summable tailMass :=
  (zetaTerm_summable (show 2 ≤ 4 by decide)).div_const _

private theorem tailMass_tsum : ∑' k, tailMass k = 1 := by
  rw [show (∑' k, tailMass k) = zeta 4 / zeta 4 from tsum_div_const]
  exact div_self (zeta_pos (show 2 ≤ 4 by decide)).ne'

private noncomputable def tailLaw : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (tailMass k), ENNReal.summable.hasSum_iff.2 (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (tailMass_pos k).le) tailMass_summable,
      tailMass_tsum, ENNReal.ofReal_one])⟩

private theorem tailLaw_toReal (k : ℕ) : (tailLaw k).toReal = tailMass k :=
  ENNReal.toReal_ofReal (tailMass_pos k).le

private theorem tailLaw_ne (k : ℕ) : tailLaw k ≠ 0 :=
  (ENNReal.toReal_pos_iff.mp (tailLaw_toReal k ▸ tailMass_pos k)).1.ne'

private theorem tail_first_summable : Summable (fun k : ℕ => (k : ℝ) * tailMass k) := by
  have h3 := zetaTerm_summable (show 2 ≤ 3 by decide)
  have h4 := zetaTerm_summable (show 2 ≤ 4 by decide)
  refine ((h3.sub h4).div_const (zeta 4)).congr fun k => ?_
  dsimp [tailMass, zetaTerm]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private noncomputable def tailSeries (p : ℕ) (b : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ p * (b ^ k * tailMass k)

private theorem tailSeries_bound {p : ℕ} {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ‖(k : ℝ) ^ p * (b ^ k * tailMass k)‖ ≤ (k : ℝ) ^ p * tailMass k := by
  rw [Real.norm_of_nonneg (by positivity [hb.1, (tailMass_pos k).le])]
  gcongr
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hb.1 hb.2) (tailMass_pos k).le).trans_eq
    (one_mul _)

private theorem tailSeries_dom {p : ℕ} (hp : p ≤ 1) :
    Summable (fun k : ℕ => (k : ℝ) ^ p * tailMass k) := by
  interval_cases p
  · simpa using tailMass_summable
  · simpa using tail_first_summable

private theorem tailSeries_continuous {p : ℕ} (hp : p ≤ 1) :
    ContinuousOn (tailSeries p) (Set.Icc 0 1) :=
  continuousOn_tsum (fun _ => by fun_prop) (tailSeries_dom hp)
    (fun _ _ hb => tailSeries_bound hb _)

private theorem tailSeries_zero_pos {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    0 < tailSeries 0 b := by
  have hs : Summable (fun k : ℕ => (k : ℝ) ^ 0 * (b ^ k * tailMass k)) :=
    (tailSeries_dom (by decide : 0 ≤ 1)).of_norm_bounded (tailSeries_bound hb)
  have h := hs.le_tsum 0 (fun k _ => by positivity [hb.1, (tailMass_pos k).le])
  exact (tailMass_pos 0).trans_le (by simpa [tailSeries] using h)

private noncomputable def tailMean (b : ℝ) : ℝ := tailSeries 1 b / tailSeries 0 b

private theorem tailMean_continuous : ContinuousOn tailMean (Set.Icc 0 1) :=
  (tailSeries_continuous (by decide)).div (tailSeries_continuous (by decide))
    (fun _ hb => (tailSeries_zero_pos hb).ne')

private theorem tailMean_zero : tailMean 0 = 0 := by
  have hz : tailSeries 1 0 = 0 := by
    unfold tailSeries
    have hz' (k : ℕ) : (k : ℝ) ^ 1 * ((0 : ℝ) ^ k * tailMass k) = 0 := by
      cases k <;> simp
    simp only [hz', tsum_zero]
  simp [tailMean, hz]

private theorem tailMean_one_pos : 0 < tailMean 1 := by
  apply div_pos _ (tailSeries_zero_pos (by simp))
  have h := tail_first_summable.le_tsum 1 (fun k _ => by positivity [(tailMass_pos k).le])
  exact (tailMass_pos 1).trans_le (by simpa [tailSeries] using h)

example : tailMean 1 = (zeta 3 - zeta 4) / zeta 4 := by
  have hden : tailSeries 0 1 = 1 := by simpa [tailSeries] using tailMass_tsum
  have hnum : zeta 3 - zeta 4 = ∑' k, (zetaTerm 3 k - zetaTerm 4 k) :=
    ((zetaTerm_summable (show 2 ≤ 3 by decide)).tsum_sub
      (zetaTerm_summable (show 2 ≤ 4 by decide))).symm
  rw [tailMean, hden, div_one, tailSeries, hnum, ← tsum_div_const]
  apply tsum_congr
  intro k
  dsimp [tailMass, zetaTerm]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [one_pow, pow_one, one_mul]
  field_simp
  ring

private theorem tail_summable {θ : ℝ} (hθ : θ ≤ 0) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (tailLaw k).toReal) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) tailMass_summable
  rw [tailLaw_toReal]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hθ (Nat.cast_nonneg _)))
    (tailMass_pos k).le

private theorem tailMean_eq_tilted {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    stepMean (tiltedStepLaw tailLaw (Real.log b)
      (tail_summable (Real.log_nonpos hb.le hb1))) = tailMean b := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw]
  unfold tailMean tailSeries tiltMass
  simp_rw [tailLaw_toReal, mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb,
    pow_zero, one_mul, mul_assoc]

-- The intermediate value argument uses b = exp θ, with b = 0 the endpoint at θ = -∞.
private theorem tail_match_at {m : ℝ} (hm : 0 < m) (hm1 : m < tailMean 1) :
    ∃ θ, ∃ hθ : θ < 0, stepMean (tiltedStepLaw tailLaw θ (tail_summable hθ.le)) = m := by
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc zero_le_one tailMean_continuous
    (show m ∈ Set.Icc (tailMean 0) (tailMean 1) by
      rw [tailMean_zero]
      exact ⟨hm.le, hm1.le⟩)
  have hb0 : 0 < b := hb.1.lt_of_ne' (fun h => hm.ne' (he.symm.trans (h ▸ tailMean_zero)))
  have hb1 : b < 1 := hb.2.lt_of_ne (fun h => hm1.ne (he.symm.trans (h ▸ rfl)))
  exact ⟨Real.log b, Real.log_neg hb0 hb1, (tailMean_eq_tilted hb0 hb1.le).trans he⟩

private theorem tail_matches :
    ∃ θ : ℕ → ℝ, ∃ hθ : ∀ n, θ n < 0,
      ∀ᶠ n in atTop, stepMean (movingStepLaw tailLaw θ
        (fun n => tail_summable (hθ n).le) n) = targetMean n := by
  classical
  let good (n : ℕ) := 0 < targetMean n ∧ targetMean n < tailMean 1
  let param (n : ℕ) (h : good n) := (tail_match_at h.1 h.2).choose
  have hparam (n : ℕ) (h : good n) := (tail_match_at h.1 h.2).choose_spec
  let θ (n : ℕ) := if h : good n then param n h else -1
  have hθ (n : ℕ) : θ n < 0 := by
    unfold θ
    split
    · rename_i h
      exact (hparam n h).choose
    · norm_num
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    targetMean_zero.eventually (gt_mem_nhds tailMean_one_pos)] with n hn hmean
  have h : good n := ⟨targetMean_pos hn, hmean⟩
  change stepMean (tiltedStepLaw tailLaw (θ n) _) = targetMean n
  revert hθ
  simp only [θ, dite_eq_left h]
  exact fun _ => (hparam n h).choose_spec

example {η : ℝ} (hη : 0 < η) :
    ¬ Summable (fun k : ℕ => Real.exp (η * (k : ℝ)) * (tailLaw k).toReal) := by
  have harg : Tendsto (fun k : ℕ => η * ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop hη
  have hc : 0 < Real.exp (-η) * η ^ 4 / zeta 4 :=
    div_pos (by positivity) (zeta_pos (by decide))
  have hdiv := ((Real.tendsto_exp_div_pow_atTop 4).comp harg).const_mul_atTop hc
  have hlim : Tendsto (fun k : ℕ => Real.exp (η * (k : ℝ)) * (tailLaw k).toReal)
      atTop atTop := by
    refine hdiv.congr fun k => ?_
    change Real.exp (-η) * η ^ 4 / zeta 4 *
      (Real.exp (η * ((k : ℝ) + 1)) / (η * ((k : ℝ) + 1)) ^ 4) = _
    rw [tailLaw_toReal, tailMass, zetaTerm]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have he : Real.exp (-η) * Real.exp (η * ((k : ℝ) + 1)) = Real.exp (η * (k : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← he]
    field_simp [hη.ne', hk, (zeta_pos (show 2 ≤ 4 by decide)).ne']
  intro hs
  exact not_tendsto_atTop_of_tendsto_nhds hs.tendsto_atTop_zero hlim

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

private theorem normalizer_pos_of_atoms (μ : PMF ℕ)
    (h0 : μ 0 ≠ 0) (h1 : μ 1 ≠ 0) (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights μ) n (endpoint n) := by
  let p : WeightedBridge.Bridge n (endpoint n) :=
    ⟨unitBridgeVec n (endpoint n), sum_unitBridgeVec (Nat.sqrt_le_self n)⟩
  rw [WeightedBridge.normalizer]
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨p, Finset.mem_univ _, ?_⟩
  rw [WeightedBridge.weight]
  apply Finset.prod_pos
  intro i _
  apply ENNReal.toNNReal_pos
  · change μ (unitBridgeVec n (endpoint n) i) ≠ 0
    unfold unitBridgeVec
    split_ifs <;> assumption
  · exact PMF.apply_ne_top _ _

private noncomputable def half : ℝ≥0 := 1 / 2

private theorem half_strict : half ∈ Ioo (0 : ℝ≥0) 1 := by
  constructor <;> norm_num [half]

private noncomputable def residualCount (n : ℕ) := n - ⌊(half : ℝ) * n⌋₊

private theorem residual_fraction :
    Tendsto (fun n => (residualCount n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hf := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (by norm_num : 0 ≤ (half : ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hf
  rw [show (1 : ℝ) - (half : ℝ) = 1 / 2 by norm_num [half]] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  have hfloor : ⌊(half : ℝ) * n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) (by norm_num [half])
  dsimp [residualCount]
  rw [Nat.cast_sub hfloor, sub_div, div_self hn0]

private noncomputable def scale (n : ℕ) : ℝ := Real.sqrt (endpoint n : ℝ)

private theorem scale_top : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp endpoint_atTop)

private theorem scale_pos : ∀ᶠ n in atTop, 0 < scale n :=
  (scale_top.eventually_ge_atTop 1).mono fun _ hn => zero_lt_one.trans_le hn

private noncomputable def constantPrefix (v : ℝ) : D (half : ℝ) ℝ :=
  ofContinuous ⟨fun _ => v, continuous_const⟩

private theorem half_check (μ : PMF ℕ) (h0 : μ 0 ≠ 0) (h1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hs : ∀ n, Summable (fun j : ℕ => Real.exp (θ n * (j : ℝ)) * (μ j).toReal))
    (hm : ∀ᶠ n in atTop, stepMean (movingStepLaw μ θ hs n) = targetMean n) :
    let ν := movingStepLaw μ θ hs
    let P := fun n => movingBridgeLaw μ endpoint scale n (normalizer_pos_of_atoms μ h0 h1 n)
    UniformSmallEndpointResidualGaussianLLT ν endpoint residualCount (1 / 2) ∧
    Tendsto (fun n => movingWalkLaw ν endpoint scale n) atTop (𝓝 (wienerD 1 1)) ∧
    Tendsto (fun n => movingPrefixDensity ν endpoint scale n half (constantPrefix 0)) atTop
      (𝓝 (gaussianPrefixDensity 1 0 half (constantPrefix 0))) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ f : D (half : ℝ) ℝ,
      0 ≤ movingPrefixDensity ν endpoint scale n half f ∧
        movingPrefixDensity ν endpoint scale n half f ≤ C) ∧
    (∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (P n : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η) ∧
    Tendsto P atTop (𝓝 (bridgeD 1)) := by
  dsimp only
  exact ⟨smallEndpointResidualGaussianLLT μ h0 h1 θ hs endpoint endpoint_atTop targetMean_zero
      hm residualCount (by norm_num) residual_fraction,
    smallEndpointWalkLaw_tendsto μ h0 h1 θ hs endpoint endpoint_atTop targetMean_zero hm,
    smallEndpointMovingPrefixDensity_tendsto μ h0 h1 θ hs endpoint endpoint_atTop targetMean_zero
      hm half_strict tendsto_const_nhds,
    smallEndpointMovingPrefixDensity_bounded μ h0 h1 θ hs endpoint endpoint_atTop targetMean_zero
      hm half_strict,
    fun _ _ he hη => smallEndpointMovingBridge_terminalWindow μ h0 h1 θ hs endpoint
      endpoint_atTop targetMean_zero hm (normalizer_pos_of_atoms μ h0 h1) he hη,
    smallEndpointMovingBridge_tendsto μ h0 h1 θ hs endpoint endpoint_atTop targetMean_zero hm
      (normalizer_pos_of_atoms μ h0 h1)⟩

private theorem fair_residual : UniformSmallEndpointResidualGaussianLLT fairRow endpoint
    residualCount (1 / 2) :=
  (half_check fair fair_zero_ne fair_one_ne logistic
    (fun n => fair_summable (logistic n)) fair_match).1

example : Tendsto (fun n => movingBridgeLaw fair endpoint scale n
    (normalizer_pos_of_atoms fair fair_zero_ne fair_one_ne n)) atTop (𝓝 (bridgeD 1)) :=
  (half_check fair fair_zero_ne fair_one_ne logistic
    (fun n => fair_summable (logistic n)) fair_match).2.2.2.2.2

example : ∃ θ : ℕ → ℝ, ∃ hn : ∀ n, θ n < 0,
    Tendsto (fun n => movingBridgeLaw tailLaw endpoint scale n
      (normalizer_pos_of_atoms tailLaw (tailLaw_ne 0) (tailLaw_ne 1) n))
      atTop (𝓝 (bridgeD 1)) ∧
    ∀ᶠ n in atTop,
      stepMean (movingStepLaw tailLaw θ (fun n => tail_summable (hn n).le) n) = targetMean n := by
  obtain ⟨θ, hn, hm⟩ := tail_matches
  exact ⟨θ, hn, (half_check tailLaw (tailLaw_ne 0) (tailLaw_ne 1) θ
    (fun n => tail_summable (hn n).le) hm).2.2.2.2.2, hm⟩

example (ν : ℕ → PMF ℕ) (k : ℕ → ℕ) (c : ℝ) (n : ℕ) (z : ℤ) :
    smallEndpointResidualLLTError ν (fun _ => 0) k c n z = -normalDensity c 0 := by
  simp [smallEndpointResidualLLTError]

private theorem zero_count (ν : PMF ℕ) : sumMeasureZ ν 0 = Measure.dirac (0 : ℤ) := rfl

private theorem one_count (ν : PMF ℕ) (j : ℕ) : sumMeasureZ ν 1 {(j : ℤ)} = ν j := by
  rw [show sumMeasureZ ν 1 = Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure by
    simp [sumMeasureZ, BGW.Probability.RandomWalk.intWalk]]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (fun k : ℕ => (k : ℤ)) ⁻¹' {(j : ℤ)} = {j} := by ext k; simp
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem negative_atom (ν : PMF ℕ) (k : ℕ) : sumMeasureZ ν k {(-1 : ℤ)} = 0 := by
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hp (i : Fin k) :
      (Measure.map (fun j : ℕ => (j : ℤ)) ν.toMeasure) (Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iio]
    have he : (fun j : ℕ => (j : ℤ)) ⁻¹' Iio 0 = ∅ := by ext j; simp
    rw [he, measure_empty]
  have hs : (fun a : Fin k → ℤ => ∑ i, a i) ⁻¹' {(-1 : ℤ)} ⊆
      ⋃ i : Fin k, (fun a : Fin k → ℤ => a i) ⁻¹' Iio 0 := by
    intro a ha
    by_contra hb
    have hnonneg (i : Fin k) : 0 ≤ a i := by
      by_contra! hi
      exact hb (mem_iUnion.2 ⟨i, hi⟩)
    have hsum : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => hnonneg i
    have he : (∑ i, a i) = -1 := ha
    omega
  refine measure_mono_null hs (measure_iUnion_null fun i => ?_)
  exact ((measurePreserving_eval (μ := fun _ : Fin k =>
    Measure.map (fun j : ℕ => (j : ℤ)) ν.toMeasure) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet).trans (hp i)

example {n : ℕ} (hn : 2 ≤ n) :
    smallEndpointResidualLLTError fairRow endpoint (fun _ => 1) (1 / 2) n (-1) =
      -normalDensity (1 / 2) ((-1 - stepMean (fairRow n)) / scale n) ∧
    smallEndpointResidualLLTError fairRow endpoint (fun _ => 1) (1 / 2) n 0 =
      scale n * (1 - stepMean (fairRow n)) -
        normalDensity (1 / 2) (-stepMean (fairRow n) / scale n) ∧
    smallEndpointResidualLLTError fairRow endpoint (fun _ => 1) (1 / 2) n 1 =
      scale n * stepMean (fairRow n) -
        normalDensity (1 / 2) ((1 - stepMean (fairRow n)) / scale n) := by
  have hzero : sumMeasureZ (fairRow n) 1 {(0 : ℤ)} = fairRow n 0 := one_count (fairRow n) 0
  have hone : sumMeasureZ (fairRow n) 1 {(1 : ℤ)} = fairRow n 1 := one_count (fairRow n) 1
  simp [smallEndpointResidualLLTError, scale, negative_atom, hzero, hone, fairRow_mean hn,
    (fairRow_atoms hn).1, (fairRow_atoms hn).2]

example (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) (c : ℝ) (n : ℕ) (z : ℤ) :
    smallEndpointResidualLLTError ν x (fun _ => 0) c n z =
      (if z = 0 then Real.sqrt (x n : ℝ) else 0) -
        normalDensity c (z / Real.sqrt (x n : ℝ)) := by
  classical
  by_cases hz : z = 0 <;> simp [smallEndpointResidualLLTError, zero_count, hz, eq_comm]

example (ν : ℕ → PMF ℕ) (x k : ℕ → ℕ) (c : ℝ) :
    UniformSmallEndpointResidualGaussianLLT ν x k c =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
        |smallEndpointResidualLLTError ν x k c n z| < ε) := rfl

private theorem residual_atom_limit {z : ℕ → ℤ} {w : ℝ}
    (hz : Tendsto (fun n => ((z n : ℝ) - residualCount n * stepMean (fairRow n)) / scale n)
      atTop (𝓝 w)) :
    Tendsto (fun n => scale n * (sumMeasureZ (fairRow n) (residualCount n) {z n}).toReal)
      atTop (𝓝 (normalDensity (1 / 2) w)) := by
  have he : Tendsto (fun n =>
      smallEndpointResidualLLTError fairRow endpoint residualCount (1 / 2) n (z n)) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (fair_residual ε hε).mono fun _ hn => by simpa only [Real.dist_eq, sub_zero] using hn _
  simpa only [smallEndpointResidualLLTError, scale, sub_add_cancel, zero_add] using
    he.add (tendsto_normalDensity (by norm_num : (0 : ℝ) < 1 / 2) tendsto_const_nhds hz)

private noncomputable def rounded (w : ℝ) (j : ℤ) (n : ℕ) : ℤ :=
  round ((residualCount n : ℝ) * targetMean n + w * scale n) + j

private theorem rounded_center (w : ℝ) (j : ℤ) :
    Tendsto (fun n => ((rounded w j n : ℝ) - residualCount n * stepMean (fairRow n)) / scale n)
      atTop (𝓝 w) := by
  let u := fun n => (residualCount n : ℝ) * targetMean n + w * scale n
  let e := fun n => (round (u n) : ℝ) - u n + (j : ℝ)
  have hbound (n : ℕ) : |e n| ≤ 1 / 2 + |(j : ℝ)| := by
    have hr : |(round (u n) : ℝ) - u n| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round _
    exact (abs_add_le _ _).trans (add_le_add hr le_rfl)
  have hlim : Tendsto (fun n => e n / scale n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => (1 / 2 + |(j : ℝ)|) * (scale n)⁻¹)
    · filter_upwards [scale_pos] with n hn
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hbound n) (inv_nonneg.mpr hn.le)
    · simpa only [Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp scale_top).const_mul (1 / 2 + |(j : ℝ)|)
  have ht := hlim.add (tendsto_const_nhds (x := w))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [scale_pos, fair_match] with n hn hm
  rw [hm, rounded, Int.cast_add]
  change e n / scale n + w =
    ((round (u n) : ℝ) + (j : ℝ) - (residualCount n : ℝ) * targetMean n) / scale n
  dsimp [e, u]
  field_simp [hn.ne']
  ring

example (w : ℝ) :
    Tendsto (fun n => scale n * (sumMeasureZ (fairRow n) (residualCount n) {rounded w 0 n}).toReal)
      atTop (𝓝 (normalDensity (1 / 2) w)) :=
  residual_atom_limit (rounded_center w 0)

example (j : ℤ) :
    Tendsto (fun n => scale n * (sumMeasureZ (fairRow n) (residualCount n)
      {round ((residualCount n : ℝ) * stepMean (fairRow n)) + j}).toReal)
      atTop (𝓝 (normalDensity (1 / 2) 0)) := by
  refine (residual_atom_limit (rounded_center 0 j)).congr' ?_
  filter_upwards [fair_match] with n hn
  rw [hn, rounded, zero_mul, add_zero]

example : Tendsto (fun n => smallEndpointResidualLLTError fairRow endpoint residualCount
    (1 / 2) n (-1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact (fair_residual ε hε).mono fun _ hn => by simpa only [Real.dist_eq, sub_zero] using hn (-1)

example (n : ℕ) : sumMeasureZ (fairRow n) (residualCount n) {(-1 : ℤ)} = 0 :=
  negative_atom _ _

example : UniformSmallEndpointGaussianLLT fairRow endpoint := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (Nat.ne_zero_of_lt hn) : (n : ℝ) ≠ 0)).symm
  have ht := smallEndpointResidualGaussianLLT fair fair_zero_ne fair_one_ne logistic
    (fun n => fair_summable (logistic n)) endpoint endpoint_atTop targetMean_zero fair_match
    id one_pos hd
  intro ε hε
  filter_upwards [ht ε hε, fair_match, eventually_ge_atTop 1] with n hn hm hn1 z
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn1)
  have he := hn ((endpoint n : ℤ) + z)
  unfold smallEndpointLLTError smallEndpointResidualLLTError at *
  simp only [id_eq, Int.cast_add, Int.cast_natCast, hm, targetMean, mul_div_cancel₀ _ hn0,
    add_sub_cancel_left] at he
  exact he

private theorem half_prefix_atom (z : ℤ) (n : ℕ) (hn : 0 < endpoint n) :
    let f := constantPrefix (((endpoint n : ℝ) - z - (endpoint n : ℝ) / 2) / scale n)
    movingPrefixDensity fairRow endpoint scale n half f =
      (sumMeasureZ (fairRow n) (residualCount n) {z}).toReal /
        (sumMeasureZ (fairRow n) n {(endpoint n : ℤ)}).toReal := by
  dsimp only
  unfold movingPrefixDensity
  have hscale : scale n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  change (sumMeasureZ (fairRow n) (residualCount n)
    {(endpoint n : ℤ) - round
      ((((endpoint n : ℝ) - z - (endpoint n : ℝ) / 2) / scale n) * scale n +
        (endpoint n : ℝ) * (half : ℝ))}).toReal / _ = _
  rw [div_mul_cancel₀ _ hscale, show (half : ℝ) = 1 / 2 by norm_num [half]]
  have he : (endpoint n : ℝ) - (z : ℝ) - (endpoint n : ℝ) / 2 +
      (endpoint n : ℝ) * (1 / 2) = (((endpoint n : ℤ) - z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [he, round_intCast, sub_sub_cancel]

example (j : ℤ) (n : ℕ) (hn : 0 < endpoint n) :
    let z := round ((residualCount n : ℝ) * stepMean (fairRow n)) + j
    let f := constantPrefix (((endpoint n : ℝ) - z - (endpoint n : ℝ) / 2) / scale n)
    movingPrefixDensity fairRow endpoint scale n half f =
      (sumMeasureZ (fairRow n) (residualCount n) {z}).toReal /
        (sumMeasureZ (fairRow n) n {(endpoint n : ℤ)}).toReal :=
  half_prefix_atom _ n hn

example (f : D (half : ℝ) ℝ) : movingPrefixDensity fairRow endpoint scale 0 half f = 1 := by
  simp [movingPrefixDensity, endpoint, scale, zero_count]

example :
    Tendsto (fun n => movingPrefixDensity fairRow endpoint scale n half (constantPrefix 0))
      atTop (𝓝 (Real.sqrt 2)) := by
  have h := (half_check fair fair_zero_ne fair_one_ne logistic
    (fun n => fair_summable (logistic n)) fair_match).2.2.1
  have he : gaussianPrefixDensity 1 0 half (constantPrefix 0) = Real.sqrt 2 := by
    have hφ : endValue half (constantPrefix 0) = 0 := rfl
    unfold gaussianPrefixDensity
    rw [hφ]
    norm_num [half, normalDensity]
    exact mul_div_cancel_right₀ _ (by positivity)
  rwa [he] at h

end BGW.Probability.BridgeConvergence
