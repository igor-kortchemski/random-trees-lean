/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.BridgeConvergence.SmallEndpointLLT

/-!
# Narrow checks for the small-endpoint local limit theorem

Exact checks of transport, and local limit applications to logistic and polynomial-tail tilts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

example (ν : ℕ → PMF ℕ) (z : ℤ) :
    smallEndpointLLTError ν (fun _ => 0) 0 z = -normalDensity 1 0 := by
  simp [smallEndpointLLTError]

example (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    ∀ z ∈ ({-1, 0, 1} : Finset ℤ),
      (sumMeasureZ (tiltedStepLaw μ θ hθ) 1 {z}).toReal =
        Real.exp (θ * (z : ℝ)) / tiltMass μ θ * (sumMeasureZ μ 1 {z}).toReal := by
  intro z hz
  rcases (by simpa using hz : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl
  · simpa using sumMeasureZ_tiltedStepLaw_atom μ θ hθ 1 (-1)
  · simpa using sumMeasureZ_tiltedStepLaw_atom μ θ hθ 1 0
  · simpa using sumMeasureZ_tiltedStepLaw_atom μ θ hθ 1 1

example (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ)) :
    UniformSmallEndpointGaussianLLT (movingStepLaw μ θ hθ) x :=
  smallEndpointGaussianLLT μ hμ0 hμ1 θ hθ x hx hxn hmatch

example (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) :
    UniformSmallEndpointGaussianLLT ν x =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
        |smallEndpointLLTError ν x n z| < ε) := rfl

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

private theorem impossible_error (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) (n : ℕ) :
    smallEndpointLLTError ν x n (-(x n : ℤ) - 1) =
      -normalDensity 1 (((-(x n : ℤ) - 1 : ℤ) : ℝ) / Real.sqrt (x n : ℝ)) := by
  have ha : sumMeasureZ (ν n) n {(-1 : ℤ)} = 0 := by
    rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hp (i : Fin n) :
        (Measure.map (fun j : ℕ => (j : ℤ)) (ν n).toMeasure) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iio]
      have he : (fun j : ℕ => (j : ℤ)) ⁻¹' Set.Iio 0 = ∅ := by ext j; simp
      rw [he, measure_empty]
    have hs : (fun a : Fin n → ℤ => ∑ i, a i) ⁻¹' {(-1 : ℤ)} ⊆
        ⋃ i : Fin n, (fun a : Fin n → ℤ => a i) ⁻¹' Set.Iio 0 := by
      intro a ha
      by_contra hb
      have hnonneg (i : Fin n) : 0 ≤ a i := by
        by_contra! hi
        exact hb (Set.mem_iUnion.2 ⟨i, hi⟩)
      have hsum : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => hnonneg i
      have he : (∑ i, a i) = -1 := ha
      omega
    refine measure_mono_null hs (measure_iUnion_null fun i => ?_)
    exact ((measurePreserving_eval (μ := fun _ : Fin n =>
      Measure.map (fun j : ℕ => (j : ℤ)) (ν n).toMeasure) i).measure_preimage
        measurableSet_Iio.nullMeasurableSet).trans (hp i)
  unfold smallEndpointLLTError
  rw [show (x n : ℤ) + (-(x n : ℤ) - 1) = -1 by omega, ha]
  simp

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

example : targetMean 1 = 1 ∧ logistic 1 = 0 := by
  have hm : targetMean 1 = 1 := by norm_num [targetMean, show Nat.sqrt 1 = 1 by decide]
  exact ⟨hm, by simp [logistic, hm]⟩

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

example {n p : ℕ} (hn : 2 ≤ n) (hp : 0 < p) :
    (fairRow n 0).toReal = 1 - targetMean n ∧
    (fairRow n 1).toReal / targetMean n = 1 ∧
    stepRawMoment (fairRow n) p / stepMean (fairRow n) = 1 ∧
    stepVariance (fairRow n) / stepMean (fairRow n) = 1 - targetMean n := by
  have hm := (targetMean_pos (show 1 ≤ n by omega)).ne'
  refine ⟨(fairRow_atoms hn).1, ?_, ?_, ?_⟩
  · rw [(fairRow_atoms hn).2, div_self hm]
  · rw [fairRow_raw hn hp, fairRow_mean hn, div_self hm]
  · rw [stepVariance, ← stepRawMoment_two, fairRow_raw hn (by decide), fairRow_mean hn]
    field_simp

private theorem fairRow_char {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    stepCharFun (fairRow n) u =
      (1 - (targetMean n : ℂ)) + (targetMean n : ℂ) * Complex.exp (u * Complex.I) := by
  rw [stepCharFun_apply_tsum, tsum_two_atoms]
  · simp [(fairRow_atoms hn).1, (fairRow_atoms hn).2, mul_comm]
  · intro k h0 h1
    simp [fairRow_off n h0 h1]

example {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    1 - ‖stepCharFun (fairRow n) u‖ ^ 2 =
      2 * targetMean n * (1 - targetMean n) * (1 - Real.cos u) := by
  rw [fairRow_char hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [congrArg (fun t : ℝ => (targetMean n)^2 * t) (Real.sin_sq_add_cos_sq u)]

private theorem fairRow_pi {n : ℕ} (hn : 2 ≤ n) :
    ‖stepCharFun (fairRow n) Real.pi‖ ^ n = |1 - 2 * targetMean n| ^ n := by
  rw [fairRow_char hn, Complex.exp_pi_mul_I]
  rw [show 1 - (targetMean n : ℂ) + (targetMean n : ℂ) * -1 =
    ((1 - 2 * targetMean n : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_eq_abs]

private theorem fair_zero_ne : fair 0 ≠ 0 := by rw [fair_zero]; norm_num
private theorem fair_one_ne : fair 1 ≠ 0 := by rw [fair_one]; norm_num

example : Tendsto logistic atTop atBot := by
  apply tendsto_atBot_of_tendsto_stepMean_zero fair fair_zero_ne fair_one_ne _ _
  · exact targetMean_zero.congr' (fair_match.mono fun _ he => he.symm)
  · filter_upwards [fair_match, eventually_ge_atTop (1 : ℕ)] with n hm hn
    exact hm ▸ targetMean_pos hn

example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    ‖stepCharFun (fairRow n) 0‖ ^ n = 1 ∧
    ‖stepCharFun (fairRow n) 0‖ ^ n ≤ Real.exp (-c * (endpoint n : ℝ) * 0 ^ 2) ∧
    |1 - 2 * targetMean n| ^ n ≤ Real.exp (-c * (endpoint n : ℝ) * Real.pi ^ 2) := by
  obtain ⟨c, hc, h⟩ := eventually_stepCharFun_pow_le_exp fair fair_zero_ne fair_one_ne
    logistic (fun n => fair_summable (logistic n)) endpoint endpoint_atTop
    targetMean_zero fair_match
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hb hn
  have hz : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hp : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], le_rfl⟩
  refine ⟨?_, hb 0 hz, fairRow_pi hn ▸ hb Real.pi hp⟩
  simp [fairRow_char hn]

example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ‖centeredStepCharFun (fairRow n) (0 / Real.sqrt (endpoint n : ℝ)) ^ n -
      (Real.exp (-(0 : ℝ) ^ 2 / 2) : ℂ)‖ < ε := by
  have h := eventually_smallEndpoint_centered_pow_sub fair fair_zero_ne fair_one_ne
    logistic (fun n => fair_summable (logistic n)) endpoint endpoint_atTop
    targetMean_zero fair_match 0 hε
  exact h.mono fun _ hn => hn 0 (by simp)

private theorem fair_llt : UniformSmallEndpointGaussianLLT fairRow endpoint :=
  smallEndpointGaussianLLT fair fair_zero_ne fair_one_ne logistic
    (fun n => fair_summable (logistic n)) endpoint endpoint_atTop targetMean_zero fair_match

private def offsets (n : ℕ) : Finset ℤ := {0, 1, -1, -(endpoint n : ℤ)}

private theorem llt_offsets {ν : ℕ → PMF ℕ}
    (h : UniformSmallEndpointGaussianLLT ν endpoint) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ z ∈ offsets n, |smallEndpointLLTError ν endpoint n z| < ε) ∧
      |-normalDensity 1 (((-(endpoint n : ℤ) - 1 : ℤ) : ℝ) /
        Real.sqrt (endpoint n : ℝ))| < ε := by
  filter_upwards [h ε hε] with n hn
  exact ⟨fun z _ => hn z, impossible_error ν endpoint n ▸ hn (-(endpoint n : ℤ) - 1)⟩

example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ z ∈ offsets n, |smallEndpointLLTError fairRow endpoint n z| < ε) ∧
      |-normalDensity 1 (((-(endpoint n : ℤ) - 1 : ℤ) : ℝ) /
        Real.sqrt (endpoint n : ℝ))| < ε :=
  llt_offsets fair_llt hε

example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ offsets n,
      |Real.sqrt (endpoint n : ℝ) *
          (Real.exp (logistic n * ((endpoint n : ℝ) + (z : ℝ))) /
            tiltMass fair (logistic n) ^ n) *
          (sumMeasureZ fair n {(endpoint n : ℤ) + z}).toReal -
        normalDensity 1 ((z : ℝ) / Real.sqrt (endpoint n : ℝ))| < ε := by
  filter_upwards [smallEndpointLLT fair logistic (fun n => fair_summable (logistic n))
    endpoint fair_llt ε hε, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hs : (1 : ℤ) ≤ endpoint n := by
    exact_mod_cast (Nat.le_sqrt.2 (by simpa using hn1) : 1 ≤ endpoint n)
  intro z hz
  apply hn z
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> omega

-- The Dirichlet series for ζ at the two positive integer exponents used below.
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

example : ∃ θ : ℕ → ℝ, ∃ hθ : ∀ n, θ n < 0, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop,
      (∀ z ∈ offsets n,
        |smallEndpointLLTError (movingStepLaw tailLaw θ (fun n => tail_summable (hθ n).le))
          endpoint n z| < ε) ∧
      |-normalDensity 1 (((-(endpoint n : ℤ) - 1 : ℤ) : ℝ) /
        Real.sqrt (endpoint n : ℝ))| < ε := by
  obtain ⟨θ, hθ, hm⟩ := tail_matches
  refine ⟨θ, hθ, fun ε hε => llt_offsets ?_ hε⟩
  exact smallEndpointGaussianLLT tailLaw (tailLaw_ne 0) (tailLaw_ne 1) θ
    (fun n => tail_summable (hθ n).le) endpoint endpoint_atTop targetMean_zero hm

end BGW.Probability.BridgeConvergence
