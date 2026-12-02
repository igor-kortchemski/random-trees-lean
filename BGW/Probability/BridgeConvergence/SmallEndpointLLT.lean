/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAssembly

import all BGW.Probability.BridgeConvergence.SmallEndpointLLTAux
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Local limit theorem at small endpoints

For natural-valued steps with positive atoms at zero and one, exponentially tilted laws whose means
are `x n / n` satisfy a lattice Gaussian local limit theorem when `x n → ∞` and `x n / n → 0`.
The scale is `√(x n)`, the limiting density is `normalDensity 1`, and the integer offset is
unrestricted in the tilted statement. Transport back to the original law uses the exponential tilt
factor and restricts the offset to `-(x n : ℤ) ≤ z`.

The Fourier proof uses the two-atom modulus defect on `[-π, π]`. Degenerate values at `n = 0` or
`x n = 0`, and all totalized real divisions and series, are inherited from the existing API; the
asymptotic hypotheses make them irrelevant eventually.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- The signed difference between the atom multiplied by `√(x n)` and the standard Gaussian
density at `z / √(x n)`, at integer offset `z`. At `x n = 0` the value is `-normalDensity 1 0`;
eventual positivity is supplied by the limit hypotheses. -/
noncomputable def smallEndpointLLTError (ν : ℕ → PMF ℕ) (x : ℕ → ℕ)
    (n : ℕ) (z : ℤ) : ℝ :=
  Real.sqrt (x n : ℝ) * (sumMeasureZ (ν n) n {(x n : ℤ) + z}).toReal -
    normalDensity 1 ((z : ℝ) / Real.sqrt (x n : ℝ))

/-- Uniform Gaussian lattice approximation on all integer offsets, with one eventual threshold
for each error tolerance. Impossible endpoints are included through their Gaussian-tail error. -/
def UniformSmallEndpointGaussianLLT (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ, |smallEndpointLLTError ν x n z| < ε

private theorem sumMeasureZ_eq_map_sum' (ν : PMF ℕ) (n : ℕ) :
    sumMeasureZ ν n = Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) =
      Measure.pi (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin n => ν.toMeasure)
      (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private theorem sumMeasureZ_atom_toReal_eq_tsum (ν : PMF ℕ) (n : ℕ) (z : ℤ) :
    (sumMeasureZ ν n {z}).toReal = ∑' x : Fin n → ℕ,
      if (∑ i, (x i : ℤ)) = z then ∏ i, (ν (x i)).toReal else 0 := by
  rw [sumMeasureZ_eq_map_sum', Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton z)]
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
  have hfin (x : Fin n → ℕ) :
      (((fun x : Fin n → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {z}).indicator
        (fun x => (Measure.pi fun _ : Fin n => ν.toMeasure) {x}) x) ≠ ∞ := by
    by_cases hx : (∑ i, (x i : ℤ)) = z
    · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hx, ite_true,
        Measure.pi_singleton,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact ENNReal.prod_ne_top (fun i _ => PMF.apply_ne_top ν (x i))
    · simp [Set.indicator, hx]
  conv_lhs => rw [ENNReal.tsum_toReal_eq hfin]
  apply tsum_congr
  intro x
  by_cases hx : (∑ i, (x i : ℤ)) = z
  · simp [hx, Set.indicator, Measure.pi_singleton, ENNReal.toReal_prod,
    PMF.toMeasure_apply_singleton]
  · simp [hx, Set.indicator]

/-- Exponential tilting transports every integer convolution atom by `exp (θ z)` divided by the
`n`th power of the real normalizer. For negative `z`, both displayed atoms are zero. -/
theorem sumMeasureZ_tiltedStepLaw_atom (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (n : ℕ) (z : ℤ) :
    (sumMeasureZ (tiltedStepLaw μ θ hθ) n {z}).toReal =
      Real.exp (θ * (z : ℝ)) / tiltMass μ θ ^ n * (sumMeasureZ μ n {z}).toReal := by
  classical
  rw [sumMeasureZ_atom_toReal_eq_tsum, sumMeasureZ_atom_toReal_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro x
  by_cases hx : (∑ i, (x i : ℤ)) = z
  · simp only [hx, ite_true]
    simp_rw [tiltedStepLaw_apply_toReal]
    have hxr : (∑ i, (x i : ℝ)) = (z : ℝ) := by exact_mod_cast hx
    calc
      (∏ i, Real.exp (θ * (x i : ℝ)) * (μ (x i)).toReal / tiltMass μ θ) =
          (∏ i, Real.exp (θ * (x i : ℝ))) * (∏ i, (μ (x i)).toReal) /
            tiltMass μ θ ^ n := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      _ = Real.exp (θ * (z : ℝ)) / tiltMass μ θ ^ n * ∏ i, (μ (x i)).toReal := by
        rw [← Real.exp_sum]
        rw [← Finset.mul_sum, hxr]
        ring
  · simp [hx]

private theorem summable_pmf_toReal (μ : PMF ℕ) :
    Summable (fun j : ℕ => (μ j).toReal) := by
  apply ENNReal.summable_toReal
  rw [μ.tsum_coe]
  simp

private theorem tendsto_scaled_unnormalizedMoment (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hθbot : Tendsto θ atTop atBot)
    (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n => ∑' j : ℕ, (j : ℝ) ^ p *
      Real.exp (θ n * ((j : ℝ) - 1)) * (μ j).toReal) atTop (𝓝 (μ 1).toReal) := by
  obtain ⟨N, hN⟩ := (hθbot.eventually_le_atBot (-1)).exists
  let Θ := θ N
  have hΘ : Θ < 0 := hN.trans_lt (by norm_num)
  have hdom0 := summable_polynomial_tilt_of_neg μ hΘ p
  have hdom : Summable (fun j : ℕ => (j : ℝ) ^ p *
      Real.exp (Θ * ((j : ℝ) - 1)) * (μ j).toReal) := by
    convert hdom0.mul_left (Real.exp (-Θ)) using 1
    ext j
    rw [show (j : ℝ) ^ p * Real.exp (Θ * ((j : ℝ) - 1)) * (μ j).toReal =
      Real.exp (-Θ) * ((j : ℝ) ^ p * Real.exp (Θ * (j : ℝ)) * (μ j).toReal) by
        rw [show Θ * ((j : ℝ) - 1) = -Θ + Θ * (j : ℝ) by ring, Real.exp_add]
        ring]
  have hlim : Tendsto (fun n => ∑' j : ℕ, (j : ℝ) ^ p *
      Real.exp (θ n * ((j : ℝ) - 1)) * (μ j).toReal) atTop
      (𝓝 (∑' j : ℕ, if j = 1 then (μ 1).toReal else 0)) := by
    apply tendsto_tsum_of_dominated_convergence hdom
    · intro j
      rcases j with _ | _ | j
      · simp [zero_pow (by omega : p ≠ 0)]
      · simp
      · have hmul : Tendsto (fun n => θ n * ((j + 1 : ℕ) : ℝ)) atTop atBot :=
          hθbot.atBot_mul_const (by positivity)
        have he := Real.tendsto_exp_atBot.comp hmul
        have hc : Tendsto (fun _ : ℕ => ((j + 1 + 1 : ℕ) : ℝ) ^ p) atTop
            (𝓝 (((j + 1 + 1 : ℕ) : ℝ) ^ p)) := tendsto_const_nhds
        simpa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
          (by omega : j + 1 + 1 ≠ 1)] using
          (hc.mul he).mul_const ((μ (j + 1 + 1)).toReal)
    · filter_upwards [hθbot.eventually_le_atBot Θ] with n hn j
      rw [Real.norm_of_nonneg (by positivity)]
      rcases j with _ | j
      · simp [zero_pow (by omega : p ≠ 0)]
      · have harg : θ n * (((j + 1 : ℕ) : ℝ) - 1) ≤ Θ * (((j + 1 : ℕ) : ℝ) - 1) := by
          apply mul_le_mul_of_nonneg_right hn
          simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (pow_nonneg
            (Nat.cast_nonneg _) _)) ENNReal.toReal_nonneg
  simpa using hlim

private theorem tsum_pmf_toReal (μ : PMF ℕ) : ∑' j : ℕ, (μ j).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun j => PMF.apply_ne_top μ j), μ.tsum_coe]
  simp

private theorem stepMean_tilted_eq (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ θ hθ) =
      (∑' j : ℕ, (j : ℝ) * Real.exp (θ * (j : ℝ)) * (μ j).toReal) / tiltMass μ θ := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw]
  apply congrArg (fun y : ℝ => y / tiltMass μ θ)
  apply tsum_congr
  intro j
  ring

private theorem summable_firstMoment_of_pos (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (hm : 0 < stepMean (tiltedStepLaw μ θ hθ)) :
    Summable (fun j : ℕ => (j : ℝ) * Real.exp (θ * (j : ℝ)) * (μ j).toReal) := by
  by_contra h
  rw [stepMean_tilted_eq, tsum_eq_zero_of_not_summable h, zero_div] at hm
  exact hm.false

private theorem tiltMass_pos_any (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    0 < tiltMass μ θ := by
  obtain ⟨k, hk⟩ : ∃ k, μ k ≠ 0 := by
    by_contra h
    push Not at h
    have hone := μ.tsum_coe
    simp [h] at hone
  have hterm := hθ.le_tsum k (fun j _ => by positivity)
  exact (mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hk (PMF.apply_ne_top μ k))).trans_le hterm

private theorem one_sub_mean_le_zero_atom (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (hm : 0 < stepMean (tiltedStepLaw μ θ hθ)) :
    1 - stepMean (tiltedStepLaw μ θ hθ) ≤ (tiltedStepLaw μ θ hθ 0).toReal := by
  let Z := tiltMass μ θ
  let N := ∑' j : ℕ, (j : ℝ) * Real.exp (θ * (j : ℝ)) * (μ j).toReal
  have hN : Summable (fun j : ℕ => (j : ℝ) * Real.exp (θ * (j : ℝ)) * (μ j).toReal) :=
    summable_firstMoment_of_pos μ θ hθ hm
  have hZ : 0 < Z := tiltMass_pos_any μ θ hθ
  have hs : Summable (fun j : ℕ => if j = 0 then (μ 0).toReal else 0) :=
    (hasSum_single 0 (fun j hj => by simp [hj])).summable
  have hle (j : ℕ) : Real.exp (θ * (j : ℝ)) * (μ j).toReal ≤
      (j : ℝ) * Real.exp (θ * (j : ℝ)) * (μ j).toReal +
        if j = 0 then (μ 0).toReal else 0 := by
    rcases j with _ | j
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ↓reduceIte,
        add_zero]
      have hj : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      have hw : 0 ≤ Real.exp (θ * ((j + 1 : ℕ) : ℝ)) * (μ (j + 1)).toReal := by positivity
      simpa only [one_mul, mul_assoc, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hj hw
  have hsum := hN.add hs
  have hZN : Z ≤ N + (μ 0).toReal := by
    dsimp [Z, N, tiltMass]
    calc
      (∑' j : ℕ, Real.exp (θ * (j : ℝ)) * (μ j).toReal) ≤ ∑' j : ℕ,
          ((j : ℝ) * Real.exp (θ * (j : ℝ)) * (μ j).toReal +
            if j = 0 then (μ 0).toReal else 0) :=
        hθ.tsum_le_tsum hle hsum
      _ = _ := by rw [hN.tsum_add hs, tsum_ite_eq]
  have hmN : stepMean (tiltedStepLaw μ θ hθ) = N / Z := stepMean_tilted_eq μ θ hθ
  rw [hmN, tiltedStepLaw_apply_toReal]
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
  calc
    1 - N / Z = (Z - N) / Z := by field_simp
    _ ≤ (μ 0).toReal / Z := div_le_div_of_nonneg_right (by dsimp [Z, N] at *; linarith) hZ.le
    _ = _ := by rfl

/-- If a sequence of summable tilted laws has positive means tending to zero, and the base law
charges zero and one, then its tilt parameters tend to minus infinity. Eventual mean positivity
excludes the totalized zero of a divergent real first-moment series. -/
theorem tendsto_atBot_of_tendsto_stepMean_zero (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0))
    (hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n)) :
    Tendsto θ atTop atBot := by
  have hm0 : 0 < (μ 0).toReal := ENNReal.toReal_pos hμ0 (PMF.apply_ne_top μ 0)
  have hm1 : 0 < (μ 1).toReal := ENNReal.toReal_pos hμ1 (PMF.apply_ne_top μ 1)
  have hdis : Disjoint ({0} : Set ℕ) {1} := by simp
  have hmass : μ 0 + μ 1 ≤ 1 := by
    calc
      μ 0 + μ 1 = μ.toMeasure ({0} ∪ {1}) := by
        rw [measure_union hdis (measurableSet_singleton 1),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
      _ ≤ μ.toMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hmassR : (μ 0).toReal + (μ 1).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hmass
    simpa [ENNReal.toReal_add (PMF.apply_ne_top μ 0) (PMF.apply_ne_top μ 1)] using h
  have hμ0lt : (μ 0).toReal < 1 := by linarith
  rw [tendsto_atBot]
  intro b
  let δ := min (Real.exp b * (μ 1).toReal) (1 - (μ 0).toReal)
  have hδ : 0 < δ := lt_min (mul_pos (Real.exp_pos _) hm1) (by linarith)
  have hsmall : ∀ᶠ n in atTop, stepMean (movingStepLaw μ θ hθ n) < δ :=
    hmean.eventually (gt_mem_nhds hδ)
  filter_upwards [hsmall, hmeanpos] with n hn hnpos
  let ν := tiltedStepLaw μ (θ n) (hθ n)
  let Z := tiltMass μ (θ n)
  let N := ∑' j : ℕ, (j : ℝ) * Real.exp (θ n * (j : ℝ)) * (μ j).toReal
  have hZ : 0 < Z := tiltMass_pos μ hμ0 (θ n) (hθ n)
  have hN : Summable (fun j : ℕ => (j : ℝ) * Real.exp (θ n * (j : ℝ)) * (μ j).toReal) :=
    summable_firstMoment_of_pos μ (θ n) (hθ n) hnpos
  have hm : stepMean ν = N / Z := stepMean_tilted_eq μ (θ n) (hθ n)
  by_contra hb
  have hbθ : b < θ n := lt_of_not_ge hb
  by_cases hn0 : θ n ≤ 0
  · have hZle : Z ≤ 1 := by
      dsimp [Z, tiltMass]
      calc
        (∑' j : ℕ, Real.exp (θ n * (j : ℝ)) * (μ j).toReal) ≤ ∑' j : ℕ, (μ j).toReal :=
          (hθ n).tsum_le_tsum (fun j => by
            have he : Real.exp (θ n * (j : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg hn0 (Nat.cast_nonneg j))
            simpa using mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)
            (summable_pmf_toReal μ)
        _ = 1 := tsum_pmf_toReal μ
    have hnone : Real.exp (θ n * (1 : ℝ)) * (μ 1).toReal ≤ N := by
      have hle := hN.le_tsum 1 (fun j _ => by positivity)
      simpa using hle
    have hN0 : 0 ≤ N := tsum_nonneg (fun j => by positivity)
    have hNZ : N ≤ N / Z := by
      rw [le_div_iff₀ hZ]
      nlinarith
    have hlower : Real.exp b * (μ 1).toReal ≤ stepMean ν := by
      rw [hm]
      calc
        Real.exp b * (μ 1).toReal ≤ Real.exp (θ n * (1 : ℝ)) * (μ 1).toReal := by
          apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
          apply Real.exp_le_exp.mpr
          simpa using hbθ.le
        _ ≤ N := hnone
        _ ≤ N / Z := hNZ
    have hδmean : δ ≤ stepMean ν := (min_le_left _ _).trans hlower
    exact (not_lt_of_ge hδmean) (by simpa only [ν, movingStepLaw] using hn)
  · have hnpos0 : 0 < θ n := lt_of_not_ge hn0
    have hZone : 1 ≤ Z := by
      dsimp [Z, tiltMass]
      calc
        (1 : ℝ) = ∑' j : ℕ, (μ j).toReal := (tsum_pmf_toReal μ).symm
        _ ≤ ∑' j : ℕ, Real.exp (θ n * (j : ℝ)) * (μ j).toReal :=
          (summable_pmf_toReal μ).tsum_le_tsum (fun j => by
            have he : Real.exp (θ n * (j : ℝ)) ≥ 1 := by
              rw [show (1 : ℝ) = Real.exp 0 by simp]
              exact Real.exp_le_exp.mpr (mul_nonneg hnpos0.le (Nat.cast_nonneg j))
            simpa using mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg) (hθ n)
    have hp0 : (ν 0).toReal ≤ (μ 0).toReal := by
      have hp := tiltedStepLaw_apply_toReal μ (θ n) (hθ n) 0
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hp
      rw [hp, div_le_iff₀ hZ]
      nlinarith [ENNReal.toReal_nonneg (a := μ 0)]
    have hlower : 1 - (μ 0).toReal ≤ stepMean ν := by
      have hzero := one_sub_mean_le_zero_atom μ (θ n) (hθ n) hnpos
      change 1 - stepMean ν ≤ (ν 0).toReal at hzero
      linarith
    have hδmean : δ ≤ stepMean ν := (min_le_right _ _).trans hlower
    exact (not_lt_of_ge hδmean) (by simpa only [ν, movingStepLaw] using hn)

private theorem unnormalizedMoment_eq_exp_mul_scaled (μ : PMF ℕ) (θ : ℝ) (p : ℕ) :
    (∑' j : ℕ, (j : ℝ) ^ p * Real.exp (θ * (j : ℝ)) * (μ j).toReal) =
      Real.exp θ * ∑' j : ℕ, (j : ℝ) ^ p *
        Real.exp (θ * ((j : ℝ) - 1)) * (μ j).toReal := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [show θ * (j : ℝ) = θ + θ * ((j : ℝ) - 1) by ring, Real.exp_add]
  ring

private theorem pmf_apply_toReal_le_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : PMF α) (j : α) : (ν j).toReal ≤ 1 := by
  apply ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
  calc
    ν j = ν.toMeasure {j} := (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)).symm
    _ ≤ ν.toMeasure Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

/-- For each fixed positive degree, the raw moment of a degenerating tilt divided by its mean
converges to one. Only summability of each individual negative-or-positive tilt is assumed; no
positive exponential-moment neighborhood of the base law is required. -/
theorem tendsto_stepRawMoment_div_mean_tilted (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0))
    (hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n))
    (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n => stepRawMoment (movingStepLaw μ θ hθ n) p /
      stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 1) := by
  have hbot := tendsto_atBot_of_tendsto_stepMean_zero μ hμ0 hμ1 θ hθ hmean hmeanpos
  have hpLim := tendsto_scaled_unnormalizedMoment μ θ hbot p hp
  have h1Lim := tendsto_scaled_unnormalizedMoment μ θ hbot 1 le_rfl
  have h1Lim' : Tendsto (fun n => ∑' j : ℕ,
      (j : ℝ) * Real.exp (θ n * ((j : ℝ) - 1)) * (μ j).toReal) atTop
      (𝓝 (μ 1).toReal) := by simpa only [pow_one] using h1Lim
  have hm1 : (μ 1).toReal ≠ 0 :=
    (ENNReal.toReal_pos hμ1 (PMF.apply_ne_top μ 1)).ne'
  have hlim := hpLim.div h1Lim' hm1
  rw [div_self hm1] at hlim
  apply hlim.congr'
  filter_upwards [hmeanpos] with n hn
  symm
  change 0 < stepMean (tiltedStepLaw μ (θ n) (hθ n)) at hn
  let Z := tiltMass μ (θ n)
  let Np := ∑' j : ℕ, (j : ℝ) ^ p * Real.exp (θ n * (j : ℝ)) * (μ j).toReal
  let N1 := ∑' j : ℕ, (j : ℝ) * Real.exp (θ n * (j : ℝ)) * (μ j).toReal
  let Sp := ∑' j : ℕ, (j : ℝ) ^ p * Real.exp (θ n * ((j : ℝ) - 1)) * (μ j).toReal
  let S1 := ∑' j : ℕ, (j : ℝ) * Real.exp (θ n * ((j : ℝ) - 1)) * (μ j).toReal
  have hZ : Z ≠ 0 := (tiltMass_pos μ hμ0 (θ n) (hθ n)).ne'
  have hpN : Np = Real.exp (θ n) * Sp := unnormalizedMoment_eq_exp_mul_scaled μ (θ n) p
  have h1N : N1 = Real.exp (θ n) * S1 := by
    simpa only [pow_one] using unnormalizedMoment_eq_exp_mul_scaled μ (θ n) 1
  have hm : stepMean (tiltedStepLaw μ (θ n) (hθ n)) = N1 / Z := stepMean_tilted_eq μ (θ n) (hθ n)
  have hN1 : N1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at hm
    exact hn.ne' hm
  have hS1 : S1 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at h1N
    exact hN1 h1N
  change (stepRawMoment (tiltedStepLaw μ (θ n) (hθ n)) p /
    stepMean (tiltedStepLaw μ (θ n) (hθ n))) = Sp / S1
  rw [stepRawMoment_tiltedStepLaw, hm]
  change (Np / Z) / (N1 / Z) = Sp / S1
  rw [hpN, h1N]
  dsimp only [Z] at hZ ⊢
  field_simp [hZ, hS1, Real.exp_ne_zero (θ n)]

/-- The variance of a degenerating tilt is asymptotic to its mean. The premises force the tilt to be
eventually negative, so the first two moments are finite there and `stepVariance` is the
probabilistic variance. The ratio is the second raw-moment ratio minus the mean. This is the
totalized `stepVariance` from the first two raw moments, not `stepCentralVariance`. -/
theorem tendsto_stepVariance_div_mean_tilted (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0))
    (hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n)) :
    Tendsto (fun n => stepVariance (movingStepLaw μ θ hθ n) /
      stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 1) := by
  have h2 := tendsto_stepRawMoment_div_mean_tilted μ hμ0 hμ1 θ hθ hmean hmeanpos 2 (by omega)
  have hlim : Tendsto (fun n => stepRawMoment (movingStepLaw μ θ hθ n) 2 /
      stepMean (movingStepLaw μ θ hθ n) - stepMean (movingStepLaw μ θ hθ n)) atTop
      (𝓝 1) := by simpa using h2.sub hmean
  apply hlim.congr'
  filter_upwards [hmeanpos] with n hn
  unfold stepVariance
  rw [← stepRawMoment_two, ← stepRawMoment_one]
  field_simp [hn.ne']

/-- The tilted atom at zero converges to one when the positive tilted means tend to zero. -/
theorem tendsto_movingStepLaw_apply_zero_toReal (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0))
    (hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n)) :
    Tendsto (fun n => (movingStepLaw μ θ hθ n 0).toReal) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n => 1 - stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hmean
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [hmeanpos] with n hn
    exact one_sub_mean_le_zero_atom μ (θ n) (hθ n) hn
  · exact Filter.Eventually.of_forall (fun n => pmf_apply_toReal_le_one _ 0)

/-- The tilted atom at one is asymptotic to the tilted mean when that positive mean tends to zero.
-/
theorem tendsto_movingStepLaw_apply_one_toReal_div_stepMean (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    (hμ1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0))
    (hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n)) :
    Tendsto (fun n => (movingStepLaw μ θ hθ n 1).toReal /
      stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 1) := by
  have hbot := tendsto_atBot_of_tendsto_stepMean_zero μ hμ0 hμ1 θ hθ hmean hmeanpos
  have h1Lim := tendsto_scaled_unnormalizedMoment μ θ hbot 1 le_rfl
  have h1Lim' : Tendsto (fun n => ∑' j : ℕ,
      (j : ℝ) * Real.exp (θ n * ((j : ℝ) - 1)) * (μ j).toReal) atTop
      (𝓝 (μ 1).toReal) := by simpa only [pow_one] using h1Lim
  have hm1 : (μ 1).toReal ≠ 0 :=
    (ENNReal.toReal_pos hμ1 (PMF.apply_ne_top μ 1)).ne'
  have hc : Tendsto (fun _ : ℕ => (μ 1).toReal) atTop (𝓝 (μ 1).toReal) := tendsto_const_nhds
  have hlim := hc.div h1Lim' hm1
  rw [div_self hm1] at hlim
  apply hlim.congr'
  filter_upwards [hmeanpos] with n hn
  symm
  change 0 < stepMean (tiltedStepLaw μ (θ n) (hθ n)) at hn
  let Z := tiltMass μ (θ n)
  let N1 := ∑' j : ℕ, (j : ℝ) * Real.exp (θ n * (j : ℝ)) * (μ j).toReal
  let S1 := ∑' j : ℕ, (j : ℝ) * Real.exp (θ n * ((j : ℝ) - 1)) * (μ j).toReal
  have hZ : Z ≠ 0 := (tiltMass_pos μ hμ0 (θ n) (hθ n)).ne'
  have h1N : N1 = Real.exp (θ n) * S1 := by
    simpa only [pow_one] using unnormalizedMoment_eq_exp_mul_scaled μ (θ n) 1
  have hm : stepMean (tiltedStepLaw μ (θ n) (hθ n)) = N1 / Z := stepMean_tilted_eq μ (θ n) (hθ n)
  have hN1 : N1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at hm
    exact hn.ne' hm
  have hS1 : S1 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at h1N
    exact hN1 h1N
  change ((tiltedStepLaw μ (θ n) (hθ n) 1).toReal /
    stepMean (tiltedStepLaw μ (θ n) (hθ n))) = (μ 1).toReal / S1
  rw [tiltedStepLaw_apply_toReal, hm]
  simp only [Nat.cast_one, mul_one]
  rw [h1N]
  dsimp only [Z] at hZ ⊢
  field_simp [hZ, hS1, Real.exp_ne_zero (θ n)]

private theorem pmf_zero_one_add_le_one (ν : PMF ℕ) :
    (ν 0).toReal + (ν 1).toReal ≤ 1 := by
  have hdis : Disjoint ({0} : Set ℕ) {1} := by simp
  have h : ν 0 + ν 1 ≤ 1 := by
    calc
      ν 0 + ν 1 = ν.toMeasure ({0} ∪ {1}) := by
        rw [measure_union hdis (measurableSet_singleton 1),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
    _ ≤ ν.toMeasure Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ
  have hr := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) h
  simpa [ENNReal.toReal_add (PMF.apply_ne_top ν 0) (PMF.apply_ne_top ν 1)] using hr

private theorem norm_stepCharFun_sq_le_two_atom_defect (ν : PMF ℕ) (u : ℝ) :
    ‖stepCharFun ν u‖ ^ 2 ≤ 1 - 2 * (ν 0).toReal * (ν 1).toReal * (1 - Real.cos u) := by
  let f : ℕ → ℂ := fun j => (ν j).toReal * Complex.exp (u * (j : ℝ) * Complex.I)
  let f0 : ℕ → ℂ := fun j => if j = 0 then 0 else f j
  let R : ℕ → ℂ := fun j => if j = 1 then 0 else f0 j
  have hf : Summable f := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      (summable_pmf_toReal ν)
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simp [Complex.norm_exp, Complex.mul_re]
  have hf0 : Summable f0 := by
    apply (hf.update 0 0).congr
    intro j
    by_cases hj : j = 0 <;> simp [f0, Function.update, hj]
  have hR : Summable R := by
    apply (hf0.update 1 0).congr
    intro j
    by_cases hj : j = 1 <;> simp [R, Function.update, hj]
  have hsplit : stepCharFun ν u = (ν 0).toReal +
      (ν 1).toReal * Complex.exp (u * Complex.I) + ∑' j, R j := by
    rw [stepCharFun_apply_tsum, hf.tsum_eq_add_tsum_ite 0, hf0.tsum_eq_add_tsum_ite 1]
    simp [f, f0, R, add_assoc]
  let g : ℕ → ℝ := fun j => if j = 0 then 0 else (ν j).toReal
  let gr : ℕ → ℝ := fun j => if j = 1 then 0 else g j
  have hg : Summable g := by
    apply ((summable_pmf_toReal ν).update 0 0).congr
    intro j
    by_cases hj : j = 0 <;> simp [g, Function.update, hj]
  have hgr : Summable gr := by
    apply (hg.update 1 0).congr
    intro j
    by_cases hj : j = 1 <;> simp [gr, Function.update, hj]
  have hmass : (∑' j, gr j) = 1 - (ν 0).toReal - (ν 1).toReal := by
    have h0 := (summable_pmf_toReal ν).tsum_eq_add_tsum_ite 0
    have h1 := hg.tsum_eq_add_tsum_ite 1
    rw [tsum_pmf_toReal] at h0
    change 1 = (ν 0).toReal + ∑' j, g j at h0
    change (∑' j, g j) = g 1 + ∑' j, gr j at h1
    simp [g] at h1
    linarith
  have hRle : ‖∑' j, R j‖ ≤ 1 - (ν 0).toReal - (ν 1).toReal := by
    calc
      ‖∑' j, R j‖ ≤ ∑' j, ‖R j‖ := norm_tsum_le_tsum_norm hR.norm
      _ = ∑' j, gr j := by
        apply tsum_congr
        intro j
        by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;>
          simp [R, f0, f, gr, g, h0, h1, Complex.norm_exp, Complex.mul_re]
      _ = _ := hmass
  let a := (ν 0).toReal
  let b := (ν 1).toReal
  let q := 1 - a - b
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.exp (u * Complex.I)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := by dsimp [q, a, b]; linarith [pmf_zero_one_add_le_one ν]
  have hcos : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
  have hzsq : ‖z‖ ^ 2 = (a + b) ^ 2 - 2 * a * b * (1 - Real.cos u) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re,
      Complex.exp_im, Complex.I_re, Complex.I_im, Real.exp_zero, mul_zero, mul_one, one_mul,
      zero_add, add_zero]
    calc
      _ = a ^ 2 + b ^ 2 * (Real.cos u ^ 2 + Real.sin u ^ 2) +
          2 * a * b * Real.cos u := by ring
      _ = _ := by
        rw [show Real.cos u ^ 2 + Real.sin u ^ 2 = 1 by
          nlinarith [Real.sin_sq_add_cos_sq u]]
        ring
  have hzle : ‖z‖ ≤ a + b := by
    have hnon : 0 ≤ 2 * a * b * (1 - Real.cos u) := by positivity
    nlinarith [norm_nonneg z]
  have hφ : ‖stepCharFun ν u‖ ≤ ‖z‖ + q := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_right hRle _)
  have hsq : ‖stepCharFun ν u‖ ^ 2 ≤ (‖z‖ + q) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hφ 2
  have hprod : 0 ≤ (a + b - ‖z‖) * q := mul_nonneg (sub_nonneg.mpr hzle) hq
  dsimp [q] at hprod hsq ⊢
  nlinarith

/-- The two-atom defect gives an eventual global Gaussian modulus bound for the `n`th power of
the tilted characteristic function on `[-π,π]`. The same positive constant works throughout the
frequency interval and all sufficiently large row indices. -/
theorem eventually_stepCharFun_pow_le_exp (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (-Real.pi) Real.pi,
      ‖stepCharFun (movingStepLaw μ θ hθ n) u‖ ^ n ≤
        Real.exp (-c * (x n : ℝ) * u ^ 2) := by
  have hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0) := by
    apply hxn.congr'
    exact hmatch.mono (fun n hn => hn.symm)
  have hmeanlt : ∀ᶠ n in atTop, stepMean (movingStepLaw μ θ hθ n) < 1 :=
    hmean.eventually (Iio_mem_nhds zero_lt_one)
  have hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n) := by
    filter_upwards [hx.eventually_ge_atTop 1, eventually_ge_atTop 1, hmatch] with n hx1 hn1 hn
    rw [hn]
    have hxR : (0 : ℝ) < x n := by exact_mod_cast (Nat.zero_lt_of_lt hx1)
    have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    positivity
  have h0lim := tendsto_movingStepLaw_apply_zero_toReal μ θ hθ hmean hmeanpos
  have h1lim := tendsto_movingStepLaw_apply_one_toReal_div_stepMean μ hμ0 hμ1 θ hθ hmean hmeanpos
  have h0ev : ∀ᶠ n in atTop, 1 / 2 < (movingStepLaw μ θ hθ n 0).toReal :=
    h0lim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have h1ev : ∀ᶠ n in atTop,
      1 / 2 < (movingStepLaw μ θ hθ n 1).toReal / stepMean (movingStepLaw μ θ hθ n) :=
    h1lim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  refine ⟨(2 * Real.pi ^ 2)⁻¹, by positivity, ?_⟩
  filter_upwards [h0ev, h1ev, hmeanlt, hmeanpos, hmatch, eventually_ge_atTop 1] with n h0n
    h1n hmlt hmn hmatchn hn1 u hu
  let ν := movingStepLaw μ θ hθ n
  let a := (ν 0).toReal
  let b := (ν 1).toReal
  let m := stepMean ν
  let D := 2 * a * b * (1 - Real.cos u)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hm : 0 < m := hmn
  have hma : m / 2 < a := by
    have hm1 : m < 1 := hmlt
    nlinarith [h0n]
  have hmb : m / 2 < b := by
    have hb' := (lt_div_iff₀ hmn).mp h1n
    dsimp [b, m, ν]
    convert hb' using 1; ring
  have hDcos : 4 * a * b / Real.pi ^ 2 * u ^ 2 ≤ D := by
    have habs : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1, hu.2⟩
    have hc := Real.cos_le_one_sub_mul_cos_sq habs
    have hp : 0 ≤ 2 * a * b := by positivity
    have hc' := mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1) hp
    dsimp [D]
    convert hc' using 1; field_simp [Real.pi_ne_zero]; ring
  have hdef := norm_stepCharFun_sq_le_two_atom_defect ν u
  have hcu : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
  have hnon : 0 ≤ D := by exact mul_nonneg (mul_nonneg (by positivity) hb) hcu

  have hexp : ‖stepCharFun ν u‖ ≤ Real.exp (-D / 2) := by
    have he := Real.add_one_le_exp (-D)
    have hesq : (Real.exp (-D / 2)) ^ 2 = Real.exp (-D) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [← hesq] at he
    nlinarith [norm_nonneg (stepCharFun ν u), Real.exp_pos (-D / 2)]
  calc
    ‖stepCharFun (movingStepLaw μ θ hθ n) u‖ ^ n = ‖stepCharFun ν u‖ ^ n := by rfl
    _ ≤ (Real.exp (-D / 2)) ^ n := pow_le_pow_left₀ (norm_nonneg _) hexp n
    _ = Real.exp ((n : ℝ) * (-D / 2)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-(2 * Real.pi ^ 2)⁻¹ * (x n : ℝ) * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmx : (n : ℝ) * m = x n := by
        rw [show m = (x n : ℝ) / (n : ℝ) by exact hmatchn]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hn1))
        field_simp
      have hab : m / 4 ≤ a * b := by
        calc
          m / 4 = (1 / 2) * (m / 2) := by ring
          _ ≤ a * b := mul_le_mul h0n.le hmb.le (by positivity) ha
      have hab' : m / (2 * Real.pi ^ 2) ≤ 2 * a * b / Real.pi ^ 2 := by
        field_simp [Real.pi_ne_zero]
        nlinarith
      have hfin : (2 * Real.pi ^ 2)⁻¹ * (x n : ℝ) * u ^ 2 ≤ (n : ℝ) * (D / 2) := by
        calc
          (2 * Real.pi ^ 2)⁻¹ * (x n : ℝ) * u ^ 2 =
              (n : ℝ) * (m / (2 * Real.pi ^ 2) * u ^ 2) := by rw [← hmx]; ring
          _ ≤ (n : ℝ) * ((2 * a * b / Real.pi ^ 2) * u ^ 2) := by gcongr
          _ = (n : ℝ) * ((4 * a * b / Real.pi ^ 2 * u ^ 2) / 2) := by ring
          _ ≤ (n : ℝ) * (D / 2) := by gcongr
      calc
        (n : ℝ) * (-D / 2) = -((n : ℝ) * (D / 2)) := by ring
        _ ≤ -((2 * Real.pi ^ 2)⁻¹ * (x n : ℝ) * u ^ 2) := neg_le_neg hfin
        _ = -(2 * Real.pi ^ 2)⁻¹ * (x n : ℝ) * u ^ 2 := by ring


/-- On every fixed frequency band, the centered `n`th characteristic power at `t/√(x n)` is
eventually uniformly within any positive error of the standard Gaussian characteristic function.
-/
theorem eventually_smallEndpoint_centered_pow_sub (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    (hμ1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (-A) A,
      ‖centeredStepCharFun (movingStepLaw μ θ hθ n) (t / Real.sqrt (x n : ℝ)) ^ n -
        (Real.exp (-t ^ 2 / 2) : ℂ)‖ < ε := by
  have hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0) := by
    apply hxn.congr'
    exact hmatch.mono (fun n hn => hn.symm)
  have hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n) := by
    filter_upwards [hx.eventually_ge_atTop 1, eventually_ge_atTop 1, hmatch] with n hx1 hn1 hn
    rw [hn]
    have hxR : (0 : ℝ) < x n := by exact_mod_cast (Nat.zero_lt_of_lt hx1)
    have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    positivity
  have hbot := tendsto_atBot_of_tendsto_stepMean_zero μ hμ0 hμ1 θ hθ hmean hmeanpos
  exact eventually_smallEndpoint_centered_pow_sub_aux μ θ hθ hbot x hx hmatch hmean hmeanpos
    (tendsto_stepVariance_div_mean_tilted μ hμ0 hμ1 θ hθ hmean hmeanpos)
    (fun p hp => tendsto_stepRawMoment_div_mean_tilted μ hμ0 hμ1 θ hθ hmean hmeanpos p hp) A hε

/-- **Small-endpoint Gaussian LLT.** Positive base atoms at zero and one, summable tilt weights,
`x n → ∞`, `x n/n → 0`, and eventual exact mean matching imply the Gaussian lattice
approximation uniformly over every integer offset, including impossible endpoints. This is the
tilted display (`eq:mq`) in [KortchemskiMarzouk2021], Section 2.1. -/
theorem smallEndpointGaussianLLT (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ)) :
    UniformSmallEndpointGaussianLLT (movingStepLaw μ θ hθ) x := by
  intro ε hε
  obtain ⟨c, hc, hglobal⟩ := eventually_stepCharFun_pow_le_exp μ hμ0 hμ1 θ hθ x hx hxn hmatch
  have htail : Tendsto (fun A : ℝ => (2 * Real.pi)⁻¹ * 4 * Real.exp (-A)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((2 * Real.pi)⁻¹ * 4)
  obtain ⟨A, hA, hAtail⟩ := ((eventually_ge_atTop (max 2 c⁻¹)).and
    (htail.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)))).exists
  have hA2 : 2 ≤ A := (le_max_left _ _).trans hA
  have hcA : 1 ≤ c * A := by
    calc
      1 = c * c⁻¹ := by field_simp
      _ ≤ c * A := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hA) hc.le
  let a := Real.pi / 2
  let d := c * a ^ 2
  let E := ε * Real.pi / (3 * A)
  have ha : 0 < a := by dsimp [a]; positivity
  have hapi : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
  have hd : 0 < d := mul_pos hc (sq_pos_of_pos ha)
  have hE : 0 < E := div_pos (mul_pos hε Real.pi_pos) (by linarith)
  have hxc : Tendsto (fun n => (x n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hx
  have hsTop : Tendsto (fun n => Real.sqrt (x n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hxc
  have hlimX : Tendsto (fun X : ℝ => X * Real.exp (-d * X)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd
  let F := fun n => 2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ))
  have hF : Tendsto F atTop (𝓝 0) := by
    have hlimN : Tendsto (fun n => 2 * Real.pi *
        ((x n : ℝ) * Real.exp (-d * (x n : ℝ)))) atTop (𝓝 0) := by
      simpa using (hlimX.comp hxc).const_mul (2 * Real.pi)
    apply squeeze_zero' (f := F) (g := fun n => 2 * Real.pi *
      ((x n : ℝ) * Real.exp (-d * (x n : ℝ))))
    · exact Filter.Eventually.of_forall (fun n => by dsimp [F]; positivity)
    · filter_upwards [hx.eventually_ge_atTop 1] with n hn
      have hx1 : (1 : ℝ) ≤ x n := by exact_mod_cast hn
      have hsx : Real.sqrt (x n : ℝ) ≤ (x n : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hx1)
      dsimp [F]
      calc
        2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ)) ≤
            2 * Real.pi * (x n : ℝ) * Real.exp (-d * (x n : ℝ)) := by gcongr
        _ = 2 * Real.pi * ((x n : ℝ) * Real.exp (-d * (x n : ℝ))) := by ring
    · exact hlimN
  have hFs := hF.eventually (Iio_mem_nhds (by positivity : 0 < 2 * Real.pi * ε / 3))
  have hcentral := eventually_smallEndpoint_centered_pow_sub μ hμ0 hμ1 θ hθ x hx hxn hmatch A hE
  filter_upwards [hglobal, hcentral, hFs, hxn.eventually (Iio_mem_nhds zero_lt_one),
    hx.eventually_ge_atTop 1, eventually_ge_atTop 1, hmatch,
    hsTop.eventually (eventually_ge_atTop (A / a))] with n hgn hcn hFn hxn1 hx1 hn1 hmn hsn z
  let ν := movingStepLaw μ θ hθ n
  let r := Real.exp (-d * (x n : ℝ) / (n : ℝ))
  have hxR : 0 < (x n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx1)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have hxnle : (x n : ℝ) ≤ n := by
    have hl : (x n : ℝ) / (n : ℝ) < 1 := hxn1
    exact ((div_lt_one hnR).mp hl).le
  have hmean : (n : ℝ) * stepMean ν = (x n : ℝ) := by
    rw [show stepMean ν = (x n : ℝ) / (n : ℝ) from hmn]
    field_simp
  have hscaled : ((Real.sqrt (x n : ℝ) *
      (sumMeasureZ ν n {(x n : ℤ) + z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in -(Real.sqrt (x n : ℝ) * Real.pi)..(Real.sqrt (x n : ℝ) * Real.pi),
          Complex.exp (-((z : ℝ) / Real.sqrt (x n : ℝ)) * t * Complex.I) *
            centeredStepCharFun ν (t / Real.sqrt (x n : ℝ)) ^ n := by
    have hs := scaled_sumMeasureZ_atom ν (Nat.zero_lt_of_lt hx1) n ((x n : ℤ) + z)
    have hmeanc : (n : ℂ) * (stepMean ν : ℂ) = (x n : ℂ) := by exact_mod_cast hmean
    rw [hs]
    congr 2
    funext t
    congr 1
    push_cast
    rw [hmeanc]
    ring_nf
  have hlocal : ∀ u : ℝ, |u| ≤ a → ‖centeredStepCharFun ν u‖ ≤
      Real.exp (-(c * (x n : ℝ) / (n : ℝ)) * u ^ 2) := by
    intro u hu
    rw [norm_centeredStepCharFun]
    have hab : |u| ≤ Real.pi := hu.trans hapi.le
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
      (Nat.ne_of_gt (Nat.zero_lt_of_lt hn1))).mp
    calc
      ‖stepCharFun ν u‖ ^ n ≤ Real.exp (-c * (x n : ℝ) * u ^ 2) := hgn u (abs_le.mp hab)
      _ = (Real.exp (-(c * (x n : ℝ) / (n : ℝ)) * u ^ 2)) ^ n := by
        rw [← Real.exp_nat_mul]
        field_simp [hnR.ne']
  have hfar : ∀ u : ℝ, a ≤ |u| → |u| ≤ Real.pi → ‖stepCharFun ν u‖ ≤ r := by
    intro u hua hup
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
      (Nat.ne_of_gt (Nat.zero_lt_of_lt hn1))).mp
    calc
      ‖stepCharFun ν u‖ ^ n ≤ Real.exp (-c * (x n : ℝ) * u ^ 2) := hgn u (abs_le.mp hup)
      _ ≤ Real.exp (-d * (x n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hu2 : a ^ 2 ≤ u ^ 2 := by
          have hp := pow_le_pow_left₀ ha.le hua 2
          simpa only [sq_abs] using hp
        dsimp [d]
        nlinarith [mul_nonneg hc.le hxR.le]
      _ = r ^ n := by
        dsimp [r]
        rw [← Real.exp_nat_mul]
        field_simp [hnR.ne']
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hxpos : 0 < (x n : ℝ) := hxR
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hxpos) hnR
  have hcd : c * (x n : ℝ) / (n : ℝ) * ((n : ℝ) / (x n : ℝ)) = c := by
    field_simp [hnR.ne', hxR.ne']
  have hcδA : 1 ≤ c * (x n : ℝ) / (n : ℝ) * ((n : ℝ) / (x n : ℝ)) * A := by
    rw [hcd]
    exact hcA
  have hbound := abs_scaled_sub_normalDensity_le ν (n := x n) (k := n) ((x n : ℤ) + z)
    ((z : ℝ) / Real.sqrt (x n : ℝ)) 1 A a (c * (x n : ℝ) / (n : ℝ))
    ((n : ℝ) / (x n : ℝ)) r E
    (Nat.zero_lt_of_lt hx1) zero_lt_one (div_pos hnR hxR)
    (by field_simp [hxR.ne']; simp) ha hapi (div_pos (mul_pos hc hxR) hnR) hr0 hr1
    (by linarith) (by linarith)
    hcδA
    (by linarith) (by simpa [mul_comm] using (div_le_iff₀ ha).mp hsn) hlocal hfar
    (fun t ht => by simpa using (hcn t (abs_le.mp ht)).le)
    (by convert hscaled using 1; push_cast; rfl)
  have hrpow : r ^ n = Real.exp (-d * (x n : ℝ)) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    field_simp [hnR.ne']
  rw [hrpow] at hbound
  have hmain : |Real.sqrt (x n : ℝ) * (sumMeasureZ ν n {(x n : ℤ) + z}).toReal -
      normalDensity 1 ((z : ℝ) / Real.sqrt (x n : ℝ))| ≤
      (2 * Real.pi)⁻¹ * (2 * A * E + 4 * Real.exp (-A) +
        2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ))) := hbound
  have hcentralComp : (2 * Real.pi)⁻¹ * (2 * A * E) = ε / 3 := by
    dsimp [E]
    field_simp [Real.pi_ne_zero, (show A ≠ 0 by linarith)]
  have hfarComp : (2 * Real.pi)⁻¹ *
      (2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ))) < ε / 3 := by
    have hFn' : 2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ)) <
      2 * Real.pi * ε / 3 := hFn
    calc
      (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ))) <
          (2 * Real.pi)⁻¹ * (2 * Real.pi * ε / 3) :=
        mul_lt_mul_of_pos_left hFn' (by positivity)
      _ = ε / 3 := by field_simp [Real.pi_ne_zero]
  change |Real.sqrt (x n : ℝ) * (sumMeasureZ ν n {(x n : ℤ) + z}).toReal -
    normalDensity 1 ((z : ℝ) / Real.sqrt (x n : ℝ))| < ε
  apply hmain.trans_lt
  have hadd : (2 * Real.pi)⁻¹ * (2 * A * E + 4 * Real.exp (-A) +
      2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ))) =
      (2 * Real.pi)⁻¹ * (2 * A * E) + (2 * Real.pi)⁻¹ * 4 * Real.exp (-A) +
        (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.sqrt (x n : ℝ) * Real.exp (-d * (x n : ℝ))) := by
        ring
  rw [hadd, hcentralComp]
  linarith

/-- **Untilting at small endpoints.** The tilted all-offset Gaussian approximation transports to
the original-law atom multiplied by the tilt factor
`exp (θ n * (x n+z))/tiltMass μ (θ n)^n`, uniformly for `z ≥ -x n`. Offsets below this boundary
are intentionally outside the conclusion. This is the untilted display in
[KortchemskiMarzouk2021], Section 2.1. -/
theorem smallEndpointLLT (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (h : UniformSmallEndpointGaussianLLT (movingStepLaw μ θ hθ) x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ, -(x n : ℤ) ≤ z →
      |Real.sqrt (x n : ℝ) *
          (Real.exp (θ n * ((x n : ℝ) + (z : ℝ))) / tiltMass μ (θ n) ^ n) *
          (sumMeasureZ μ n {(x n : ℤ) + z}).toReal -
        normalDensity 1 ((z : ℝ) / Real.sqrt (x n : ℝ))| < ε := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz
  have hend : 0 ≤ (x n : ℤ) + z := by omega
  have hcast := Int.toNat_of_nonneg hend
  have ha := sumMeasureZ_tiltedStepLaw_atom μ (θ n) (hθ n) n
    (↑(((x n : ℤ) + z).toNat) : ℤ)
  rw [hcast] at ha
  have he := hn z
  unfold smallEndpointLLTError at he
  change |Real.sqrt (x n : ℝ) * (sumMeasureZ (tiltedStepLaw μ (θ n) (hθ n)) n
    {(x n : ℤ) + z}).toReal - normalDensity 1 ((z : ℝ) / Real.sqrt (x n : ℝ))| < ε at he
  rw [ha] at he
  convert he using 1; push_cast; ring_nf

end BGW.Probability.BridgeConvergence
