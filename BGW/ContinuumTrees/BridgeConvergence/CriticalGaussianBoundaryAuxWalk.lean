/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/

/- The `initialExceed` and `measurableSet_initialExceed` helpers are adapted from
`BGW/ContinuumTrees/BridgeConvergence/BulkGaussianAuxTerminal.lean`. -/
module

public import BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxDonsker
public import BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxMoments
public import BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime
public import BGW.ContinuumTrees.BridgeConvergence.TriangularAssembly
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
public import BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxDonsker
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxMoments
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime

/-!
# Boundary rows and unconditioned walk convergence

Rows are centered and scaled by `√n / B`. A Lyapunov-rate third-moment hypothesis supplies the
triangular Donsker input, and mean matching makes the deterministic path drift vanish.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Asymptotics

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees BGW.ContinuumTrees.BrownianD
open BGW.Probability.RandomWalk BGW.StableTrees.Attraction

namespace CriticalGaussianBoundary

private theorem integrable_pmf_nat (ν : PMF ℕ) (f : ℕ → ℝ)
    (h : Summable (fun k => (ν k).toReal * ‖f k‖)) : Integrable f ν.toMeasure := by
  have hi := integrable_sum_dirac (x := fun k : ℕ => k) (c := fun k => ν k)
    (fun k => PMF.apply_ne_top ν k) h
  rw [← Measure.sum_smul_dirac ν.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

private theorem summable_pmf_toReal (ν : PMF ℕ) : Summable (fun k => (ν k).toReal) :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem tsum_pmf_toReal (ν : PMF ℕ) : ∑' k, (ν k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top ν k), PMF.tsum_coe,
    ENNReal.toReal_one]

private theorem natCast_pow_le (k j : ℕ) (hj : j ≤ 3) : (k : ℝ) ^ j ≤ 1 + (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num
    · simp [zero_pow hj0.ne']
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := pow_le_pow_right₀ hk1 hj
    linarith

private theorem summable_pow_of_summable_cube (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) (j : ℕ) (hj : j ≤ 3) :
    Summable (fun k : ℕ => (k : ℝ) ^ j * (ν k).toReal) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    _ ((summable_pmf_toReal ν).add h3)
  intro k
  have := natCast_pow_le k j hj
  have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
  nlinarith

private theorem integral_centeredRealLaw (ν : PMF ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (h : Summable (fun k : ℕ => (ν k).toReal * ‖g ((k : ℝ) - stepMean ν)‖)) :
    ∫ x, g x ∂(centeredRealLaw ν : Measure ℝ) =
      ∑' k : ℕ, (ν k).toReal * g ((k : ℝ) - stepMean ν) := by
  change ∫ x, g x ∂(ν.toMeasure.map (fun k : ℕ => (k : ℝ) - stepMean ν)) = _
  rw [integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable,
    ν.integral_eq_tsum _ (integrable_pmf_nat ν _ h)]
  simp only [smul_eq_mul]

private theorem abs_sub_cube_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    |x - m| ^ 3 ≤ 4 * (x ^ 3 + m ^ 3) := by
  have h1 : |x - m| ≤ x + m := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : |x - m| ^ 3 ≤ (x + m) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  nlinarith [sq_nonneg (x - m), mul_nonneg (add_nonneg hx hm) (sq_nonneg (x - m))]

/-- Summability of the centered third absolute moment. -/
private theorem summable_centered_cube (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    Summable (fun k : ℕ => (ν k).toReal * ‖|(k : ℝ) - stepMean ν| ^ 3‖) := by
  have hm := stepMean_nonneg ν
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    _ ((h3.mul_left 4).add ((summable_pmf_toReal ν).mul_left (4 * stepMean ν ^ 3)))
  intro k
  have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
  have hb := abs_sub_cube_le (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

private theorem integral_centeredRealLaw_id (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    ∫ x, x ∂(centeredRealLaw ν : Measure ℝ) = 0 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pow_of_summable_cube ν h3 1 (by norm_num)
  simp only [pow_one] at h1
  rw [integral_centeredRealLaw ν (g := fun x => x) measurable_id']
  · have hexp : (fun k : ℕ => (ν k).toReal * ((k : ℝ) - stepMean ν)) =
        fun k : ℕ => (k : ℝ) * (ν k).toReal - stepMean ν * (ν k).toReal := by
      funext k; ring
    rw [hexp, Summable.tsum_sub h1 (h0.mul_left _), tsum_mul_left, tsum_pmf_toReal]
    simp only [stepMean]
    ring
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      _ (h1.add (h0.mul_left (stepMean ν)))
    intro k
    have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs]
    have hb : |(k : ℝ) - stepMean ν| ≤ k + stepMean ν := by
      rw [abs_le]; constructor <;> linarith [stepMean_nonneg ν, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith

private theorem integral_centeredRealLaw_sq (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    ∫ x, x ^ 2 ∂(centeredRealLaw ν : Measure ℝ) =
      ∑' k : ℕ, (k : ℝ) ^ 2 * (ν k).toReal - stepMean ν ^ 2 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pow_of_summable_cube ν h3 1 (by norm_num)
  have h2 := summable_pow_of_summable_cube ν h3 2 (by norm_num)
  simp only [pow_one] at h1
  set m := stepMean ν with hm
  rw [integral_centeredRealLaw ν (g := fun x => x ^ 2) (measurable_id'.pow_const 2)]
  · have hexp : (fun k : ℕ => (ν k).toReal * ((k : ℝ) - m) ^ 2) =
        fun k : ℕ => ((k : ℝ) ^ 2 * (ν k).toReal - 2 * m * ((k : ℝ) * (ν k).toReal)) +
          m ^ 2 * (ν k).toReal := by
      funext k; ring
    rw [hexp, Summable.tsum_add (h2.sub (h1.mul_left _)) (h0.mul_left _),
      Summable.tsum_sub h2 (h1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_pmf_toReal]
    rw [show (∑' k : ℕ, (k : ℝ) * (ν k).toReal) = m from rfl]
    ring
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      _ (((h2.add (h1.mul_left (2 * m))).add (h0.mul_left (m ^ 2))))
    intro k
    have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm0 : 0 ≤ m := stepMean_nonneg ν
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hν (mul_nonneg hk hm0)]

private theorem memLp_centeredRealLaw (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    MemLp id 3 (centeredRealLaw ν : Measure ℝ) := by
  have hint : Integrable (fun x : ℝ => ‖id x‖ ^ ((3 : ℝ≥0∞).toReal))
      (centeredRealLaw ν : Measure ℝ) := by
    change Integrable _ (ν.toMeasure.map (fun k : ℕ => (k : ℝ) - stepMean ν))
    rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    apply integrable_pmf_nat
    simpa [Function.comp_def, Real.norm_eq_abs] using summable_centered_cube ν h3
  exact (integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)).1 hint



private noncomputable def bdRowFactor (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt n / B n

private noncomputable def bdLyapunovBound {ν : ℕ → PMF ℕ} (B eps : ℕ → ℝ)
    (C₃ : ℝ) (N n : ℕ) : ℝ :=
  if N ≤ n then C₃ * bdRowFactor B n ^ 3 * (stepVariance (ν n) / eps n) else 0

private theorem bd_exists_scaled_rows {ν : ℕ → PMF ℕ} {B eps : ℕ → ℝ} {C₃ : ℝ}
    (hB : ∀ᶠ n in atTop, 0 < B n) (hC₃ : 0 < C₃)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) * stepVariance (ν n) / B n ^ 2) atTop (𝓝 1))
    (hmom : ∀ᶠ n in atTop, (Summable fun k : ℕ => (k : ℝ) ^ 3 * (ν n k).toReal) ∧
      0 < stepVariance (ν n) ∧ 0 < eps n ∧
      stepThirdCentralMoment (ν n) ≤ C₃ * stepVariance (ν n) / eps n)
    (hlim : Tendsto (fun n : ℕ => C₃ * ((n : ℝ) * stepVariance (ν n) / B n ^ 2) /
      (eps n * B n)) atTop (𝓝 0)) :
    ∃ (P : ℕ → ProbabilityMeasure ℝ) (M : ℕ → ℝ),
      Tendsto (fun n => M n / Real.sqrt n) atTop (𝓝 0) ∧
      BoundaryThirdMomentBound P M ∧ TriangularSecondMomentBound P 4 ∧
      Tendsto (fun n => ∫ y, y ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, P n = (centeredRealLaw (ν n)).map
        (fun y => bdRowFactor B n * y) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and (hmom.and
    (hratio.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)))))
  let P : ℕ → ProbabilityMeasure ℝ := fun n => if N ≤ n then
    (centeredRealLaw (ν n)).map (fun y => bdRowFactor B n * y)
    else ⟨Measure.dirac 0, inferInstance⟩
  let M : ℕ → ℝ := bdLyapunovBound (ν := ν) B eps C₃ N
  have hPeq : ∀ᶠ n in atTop, P n = (centeredRealLaw (ν n)).map
      (fun y => bdRowFactor B n * y) :=
    (eventually_ge_atTop N).mono fun n hn => ite_eq_left hn
  have hrow (n : ℕ) (hn : N ≤ n) :
      MemLp id 3 (P n : Measure ℝ) ∧ (∫ y, y ∂(P n : Measure ℝ)) = 0 ∧
      (∫ y, y ^ 2 ∂(P n : Measure ℝ)) = (n : ℝ) * stepVariance (ν n) / B n ^ 2 ∧
      (∫ y, |y| ^ 3 ∂(P n : Measure ℝ)) ≤ M n := by
    obtain ⟨hBn, ⟨h3, hVn, heps, hcentral⟩, hratioN⟩ := hN n hn
    let f := bdRowFactor B n
    have hf : 0 ≤ f := div_nonneg (Real.sqrt_nonneg _) hBn.le
    have hF : Measurable (fun y : ℝ => f * y) := by fun_prop
    have hP : P n = (centeredRealLaw (ν n)).map (fun y => f * y) := ite_eq_left hn
    rw [hP, ProbabilityMeasure.toMeasure_map]
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hF.aemeasurable).mpr
      ((memLp_centeredRealLaw _ h3).const_mul f), ?_, ?_, ?_⟩
    · rw [integral_map hF.aemeasurable (f := fun y : ℝ => y) (by fun_prop),
        integral_const_mul, integral_centeredRealLaw_id _ h3, mul_zero]
    · rw [integral_map hF.aemeasurable (by fun_prop)]
      simp only [mul_pow, integral_const_mul, integral_centeredRealLaw_sq _ h3]
      change f ^ 2 * stepVariance (ν n) = (n : ℝ) * stepVariance (ν n) / B n ^ 2
      dsimp [f, bdRowFactor]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp
    · have hthird : (∫ y, |y| ^ 3 ∂(centeredRealLaw (ν n) : Measure ℝ)) =
          stepThirdCentralMoment (ν n) := by
        unfold stepThirdCentralMoment stepRealMeasure
        change (∫ y, |y| ^ 3 ∂((ν n).toMeasure.map
          (fun j : ℕ => (j : ℝ) - stepMean (ν n)))) = _
        rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
          integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
      rw [integral_map hF.aemeasurable (by fun_prop)]
      simp only [abs_mul, abs_of_nonneg hf, mul_pow, integral_const_mul, hthird]
      simp only [M, bdLyapunovBound, ite_eq_left hn]
      change f ^ 3 * stepThirdCentralMoment (ν n) ≤
        C₃ * f ^ 3 * (stepVariance (ν n) / eps n)
      calc
        f ^ 3 * stepThirdCentralMoment (ν n) ≤
            f ^ 3 * (C₃ * stepVariance (ν n) / eps n) :=
          mul_le_mul_of_nonneg_left hcentral (by positivity)
        _ = C₃ * f ^ 3 * (stepVariance (ν n) / eps n) := by ring
  have hdirac (n : ℕ) (hn : ¬N ≤ n) : (P n : Measure ℝ) = Measure.dirac 0 := by
    simp [P, hn]
  refine ⟨P, M, ?_, ?_, ?_, ?_, hPeq⟩
  · apply hlim.congr'
    filter_upwards [hPeq, hB, hmom, eventually_ge_atTop N, eventually_ge_atTop 1]
      with n hnP hBn hmn hnN hn1
    obtain ⟨h3, hVn, heps, hcentral⟩ := hmn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    dsimp [M, bdLyapunovBound, bdRowFactor]
    rw [ite_eq_left hnN, div_pow]
    field_simp [hs, hBn.ne', heps.ne', hn0.ne']
    rw [Real.sq_sqrt hn0.le]
  · intro n
    by_cases hn : N ≤ n
    · exact ⟨(hrow n hn).1, (hrow n hn).2.1, (hrow n hn).2.2.2⟩
    · rw [hdirac n hn]
      have hM : 0 ≤ M n := by simp [M, bdLyapunovBound, hn]
      exact ⟨memLp_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞), by simp, by simp [hM]⟩
  · intro n
    by_cases hn : N ≤ n
    · obtain ⟨hm, hmean, hv, _⟩ := hrow n hn
      refine ⟨hm.mono_exponent (by norm_num), hmean, ?_⟩
      rw [hv]
      have hh := (hN n hn).2.2.2.le
      linarith
    · rw [hdirac n hn]
      exact ⟨memLp_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞), by simp, by simp⟩
  · exact hratio.congr' ((eventually_ge_atTop N).mono fun n hn => (hrow n hn).2.2.1.symm)

private theorem partialSum_sub_const (x : ℕ → ℝ) (c : ℝ) (K : ℕ) :
    partialSum (fun i => x i - c) K = partialSum x K - K * c := by
  simp [partialSum, Finset.sum_sub_distrib]

private theorem partialSum_const (c : ℝ) (K : ℕ) :
    partialSum (fun _ => c) K = K * c := by
  simp [partialSum]

private theorem bd_drift_uniform {ν : ℕ → PMF ℕ} {x : ℕ → ℕ} {B : ℕ → ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < B n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ))
    (hm : Tendsto (fun n => stepMean (ν n) / B n) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Set.Icc (0 : ℝ) 1,
      |movingDrift (x n) (B n) n (stepMean (ν n)) t| ≤ ε := by
  intro ε hε
  filter_upwards [hm.eventually (Iio_mem_nhds hε), hmatch, hpos,
    eventually_ge_atTop 1] with n hn hmn hsn hn1 t
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn1)
  have heq : (n : ℝ) * stepMean (ν n) = (x n : ℝ) := by rw [hmn, mul_div_cancel₀ _ hn0]
  let u := (n : ℝ) * (t : ℝ)
  have hf₁ : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hf₂ : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hf : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |partialSum (fun _ => stepMean (ν n)) ⌊u⌋₊ / B n -
    (x n : ℝ) / B n * (t : ℝ)| ≤ ε
  rw [partialSum_const, ← heq, show
    (⌊u⌋₊ : ℝ) * stepMean (ν n) / B n - ((n : ℝ) * stepMean (ν n)) / B n * (t : ℝ) =
      ((⌊u⌋₊ : ℝ) - u) * (stepMean (ν n) / B n) by dsimp [u]; ring]
  rw [abs_mul, abs_of_nonneg (div_nonneg (stepMean_nonneg _) hsn.le)]
  exact (mul_le_of_le_one_left (div_nonneg (stepMean_nonneg _) hsn.le) hf).trans hn.le

private theorem bd_walkLaw_eq_map (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) (B : ℕ → ℝ)
    {ρ : ProbabilityMeasure ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : 0 < B n)
    (hρ : ρ = (centeredRealLaw (ν n)).map (fun y => bdRowFactor B n * y)) :
    movingWalkLaw ν x B n = (stepPathLaw ρ 1
      (fun n => (Real.sqrt 2)⁻¹ * Real.sqrt n) n).map
      (shiftScale (Real.sqrt 2)⁻¹ (movingDrift (x n) (B n) n (stepMean (ν n)))) := by
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i =>
    bdRowFactor B n * ((ω i : ℝ) - stepMean (ν n))
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable
      (fun j : ℕ => bdRowFactor B n * ((j : ℝ) - stepMean (ν n)))).comp
      (measurable_pi_apply i)
  have hmap : Measure.map ctr (natIidLaw (ν n) : Measure (ℕ → ℕ)) =
      (iidLaw ρ : Measure (ℕ → ℝ)) := by
    have hrow : (ρ : Measure ℝ) = (ν n).toMeasure.map
        (fun j : ℕ => bdRowFactor B n * ((j : ℝ) - stepMean (ν n))) := by
      rw [hρ, ProbabilityMeasure.toMeasure_map]
      change Measure.map (fun y : ℝ => bdRowFactor B n * y)
        ((ν n).toMeasure.map (fun j : ℕ => (j : ℝ) - stepMean (ν n))) = _
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      rfl
    change Measure.map ctr _ = Measure.infinitePi (fun _ : ℕ => (ρ : Measure ℝ))
    simp only [hrow]
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => (ν n).toMeasure)
      (f := fun _ (j : ℕ) => bdRowFactor B n * ((j : ℝ) - stepMean (ν n)))
      (fun _ => measurable_of_countable _)
  have hfun : movingWalkPath (x n) (B n) n =
      shiftScale (Real.sqrt 2)⁻¹ (movingDrift (x n) (B n) n (stepMean (ν n))) ∘
        realStepPath 1 n ((Real.sqrt 2)⁻¹ * Real.sqrt n) ∘ ctr := by
    funext ω
    ext t
    rw [Function.comp_apply, Function.comp_apply, shiftScale_apply]
    let K := ⌊(n : ℝ) * t⌋₊
    change partialSum (fun i => (ω i : ℝ)) K / B n - (x n : ℝ) / B n * (t : ℝ) =
      (Real.sqrt 2)⁻¹ * (partialSum (ctr ω) K / ((Real.sqrt 2)⁻¹ * Real.sqrt n)) +
        (partialSum (fun _ => stepMean (ν n)) K / B n - (x n : ℝ) / B n * (t : ℝ))
    have hK : partialSum (ctr ω) K = bdRowFactor B n *
        partialSum (fun i => (ω i : ℝ) - stepMean (ν n)) K := by
      simp only [ctr, partialSum, Finset.mul_sum]
    rw [hK, partialSum_sub_const, partialSum_const]
    unfold bdRowFactor
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp [hs.ne', hsn, show Real.sqrt 2 ≠ 0 by positivity]
    ring
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingWalkLaw, ProbabilityMeasure.toMeasure_map]
  rw [hfun, coe_stepPathLaw, ← hmap,
    Measure.map_map (measurable_realStepPath 1 n _) hctr,
    Measure.map_map (measurable_shiftScale _ _) ((measurable_realStepPath 1 n _).comp hctr)]

private theorem bd_driftPath_zero_eq : driftPath 0 = id := by
  funext f
  ext t
  simp [driftPath_apply]

private theorem bd_walk_tendsto_of_rows {ν : ℕ → PMF ℕ} {x : ℕ → ℕ} {B : ℕ → ℝ}
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ))
    {ρ : ℕ → ProbabilityMeasure ℝ} {M : ℕ → ℝ}
    (hM : Tendsto (fun n => M n / Real.sqrt n) atTop (𝓝 0))
    (h3 : BoundaryThirdMomentBound ρ M) (h2 : TriangularSecondMomentBound ρ 4)
    (hvar : Tendsto (fun n => ∫ y, y ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 1))
    (hρ : ∀ᶠ n in atTop, ρ n = (centeredRealLaw (ν n)).map
      (fun y => bdRowFactor B n * y))
    (hm : Tendsto (fun n => stepMean (ν n) / B n) atTop (𝓝 0)) :
    Tendsto (fun n => movingWalkLaw ν x B n) atTop (𝓝 (wienerD 1 1)) := by
  have hD : Tendsto (fun n => stepPathLaw (ρ n) 1
      (fun n => (Real.sqrt 2)⁻¹ * Real.sqrt n) n) atTop (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
    simpa only [one_div] using
      bd_tendsto_triangularStepPathLaw hM (by norm_num : (0 : ℝ) ≤ 4) one_pos h3 h2
        (by simpa only [one_pow] using hvar)
  have hdrift : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      |movingDrift (x n) (B n) n (stepMean (ν n)) t - linearPath (-0) t| ≤ ε := by
    have hz (t : Set.Icc (0 : ℝ) 1) : linearPath (-0) t = (0 : ℝ) := by
      change (-0 : ℝ) * (t : ℝ) = 0
      simp
    simpa only [hz, sub_zero] using bd_drift_uniform hB hmatch hm
  have ht := tendsto_map_shiftScale hD (ae_mem_range_ofContinuous_wienerD _ 1)
    (Real.sqrt 2)⁻¹ hdrift
  have hid : (wienerD 1 1).map id = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rw [map_shiftScale_wienerD_sqrt_two 0, bd_driftPath_zero_eq, hid] at ht
  refine ht.congr' ?_
  filter_upwards [hρ, eventually_ge_atTop 1, hB] with n hnρ hn hs
  exact (bd_walkLaw_eq_map _ x B hn hs hnρ).symm

private def initialExceed {T : ℝ} (c r : ℝ) : Set (D T ℝ) :=
  {x | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ c ∧ r < |x t|}

/-- Initial window exceedances are measurable, by a countable detecting family of times. -/
private theorem measurableSet_initialExceed {T c r : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    MeasurableSet (initialExceed (T := T) c r) := by
  let J : Set (Set.Icc (0 : ℝ) T) := Iic ⟨c, hc0, hcT⟩
  have hJ : J.OrdConnected := ordConnected_Iic
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let KT := {q : J // q ∈ K}
  let _ : Countable KT := hKc.to_subtype
  have heq : initialExceed (T := T) c r = ⋃ q : KT, {x | r < |x q.val.val|} := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      have htJ : t ∈ J := ht
      obtain ⟨q, hq, hxq⟩ := hK ℝ x {z | r < |z|}
        (isOpen_lt continuous_const continuous_abs) ⟨t, htJ⟩ hx
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨q.val.val, q.val.property, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_eval (E := ℝ) q.val.val))

private theorem bd_initial_window_of_rows {ν : ℕ → PMF ℕ} {x : ℕ → ℕ} {B : ℕ → ℝ}
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ))
    {ρ : ℕ → ProbabilityMeasure ℝ} (h2 : TriangularSecondMomentBound ρ 4)
    (hρ : ∀ᶠ n in atTop, ρ n = (centeredRealLaw (ν n)).map
      (fun y => bdRowFactor B n * y))
    (hm : Tendsto (fun n => stepMean (ν n) / B n) atTop (𝓝 0))
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (movingWalkLaw ν x B n : Measure (D 1 ℝ)) (initialExceed c r) ≤ ENNReal.ofReal q := by
  obtain ⟨a, ha, N, hN⟩ := small_block_max (by norm_num : (0 : ℝ) ≤ 4)
    one_pos h2 (half_pos hr) hq
  let c := min a (1 / 2)
  have hc : 0 < c := lt_min ha (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hρ, hB, eventually_ge_atTop 1, eventually_ge_atTop N,
    bd_drift_uniform hB hmatch hm (r / 2) (half_pos hr)] with n hnρ hsn hn hnN hd
  let g := movingDrift (x n) (B n) n (stepMean (ν n))
  have hns : 0 < Real.sqrt (n : ℝ) := by positivity
  have hE := measurableSet_initialExceed (T := 1) (r := r) hc.le
    ((min_le_right a (1 / 2 : ℝ)).trans (by norm_num))
  rw [bd_walkLaw_eq_map _ x B hn hsn hnρ, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_shiftScale _ _) hE, coe_stepPathLaw,
    Measure.map_apply (measurable_realStepPath _ _ _) ((measurable_shiftScale _ _) hE)]
  have hsub : realStepPath 1 n ((Real.sqrt 2)⁻¹ * Real.sqrt n) ⁻¹'
      (shiftScale (Real.sqrt 2)⁻¹ g ⁻¹' initialExceed c r) ⊆
        maxExceed ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) := by
    rintro ω ⟨t, ht, hval⟩
    let K := ⌊(n : ℝ) * (t : ℝ)⌋₊
    refine ⟨K, Nat.floor_mono ?_, ?_⟩
    · simpa only [mul_comm c (n : ℝ)] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    · rw [shiftScale_apply] at hval
      change r < |(Real.sqrt 2)⁻¹ *
        (partialSum ω K / ((Real.sqrt 2)⁻¹ * Real.sqrt n)) + g t| at hval
      have he : (Real.sqrt 2)⁻¹ * (partialSum ω K / ((Real.sqrt 2)⁻¹ * Real.sqrt n)) =
          partialSum ω K / Real.sqrt (n : ℝ) := by
        field_simp [hns.ne', show Real.sqrt 2 ≠ 0 by positivity]
      rw [he] at hval
      have ha := abs_add_le (partialSum ω K / Real.sqrt (n : ℝ)) (g t)
      rw [abs_div, abs_of_pos hns] at ha
      apply (lt_div_iff₀ hns).mp
      linarith [hd t]
  have hfloor : (⌊c * n⌋₊ : ℝ) ≤ a * n + 2 := by
    have hf := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
    have hca : c ≤ a := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg (α := ℝ) n)]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  change maxTail (ρ n) ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) ≤ q
  simpa only [one_mul] using hN n hnN ⌊c * n⌋₊ hfloor

/-- Concrete unconditioned path limit and initial-window control at the Gaussian boundary. -/
private theorem bd_boundary_walk_and_initial (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ)
    (b lam : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (_hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
    let B := fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n))
    (∀ᶠ n in atTop, 0 < B n) ∧ Tendsto B atTop atTop ∧
      Tendsto (fun n => movingWalkLaw ν x B n) atTop (𝓝 (wienerD 1 1)) ∧
      Tendsto (fun n => stepMean (ν n) / B n) atTop (𝓝 0) ∧
      ∀ {r q : ℝ}, 0 < r → 0 < q → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        (movingWalkLaw ν x B n : Measure (D 1 ℝ)) (initialExceed c r) ≤ ENNReal.ofReal q := by
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n))
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := bd_isProb μ
  have hm1 := bd_summable_mom1 μ (hgf.integrable (bd_hnat μ) hα)
  obtain ⟨j, k, hjk, hj, hk⟩ := bd_two_atoms μ hθ hlr hb hm1 hmatch hx
  have hε := bd_eps_tendsto μ hgf hα hm1 hjk hj hk hθ hb hln hmatch hx
  have hequiv := bd_scale_equiv μ hgf hα hm1 hjk hj hk hθ hb hε hmatch hx
  obtain ⟨-, hT⟩ := bd_T_tendsto μ hgf hα hm1 hjk hj hk hθ hb hlr hmatch hx
  change Tendsto (fun n => (1 - b n) * B n) atTop atTop at hT
  obtain ⟨v₀, hv₀, hfacts⟩ := bd_row_facts μ hm1 hjk hj hk hε
  obtain ⟨C₃, s₀, hC₃, hs₀, hthird⟩ := bd_third_bound μ hgf hα hm1 hjk hj hk
  have hVpos : ∀ᶠ n in atTop, 0 < stepVariance (ν n) := by
    filter_upwards [hfacts, hb] with n hn hbn
    have hV : stepVariance (ν n) = bdV μ (b n) := bd_tilt_var μ hbn.1 (hθ n)
    rw [hV]
    exact hv₀.trans_le hn.2.2.2
  have hnonzero : ∀ᶠ n : ℕ in atTop, (n : ℝ) * stepVariance (ν n) ≠ 0 := by
    filter_upwards [hVpos, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact (mul_pos hn0 hn).ne'
  have hscale : Tendsto (fun n => B n ^ 2 / ((n : ℝ) * stepVariance (ν n)))
      atTop (𝓝 1) := (Asymptotics.isEquivalent_iff_tendsto_one hnonzero).mp hequiv
  have hBtop : Tendsto B atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hT
    filter_upwards [hfacts, hT.eventually_ge_atTop 0] with n hn hTn
    have hε0 : 0 < 1 - b n := hn.1
    have hε1 : 1 - b n ≤ 1 := by linarith [hn.2.1]
    have hB0 : 0 ≤ B n := by
      by_contra h0
      have : (1 - b n) * B n < 0 := mul_neg_of_pos_of_neg hε0 (lt_of_not_ge h0)
      linarith
    calc
      (1 - b n) * B n ≤ 1 * B n := mul_le_mul_of_nonneg_right hε1 hB0
      _ = B n := one_mul _
  have hB : ∀ᶠ n in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) * stepVariance (ν n) / B n ^ 2)
      atTop (𝓝 1) := by
    have h := hscale.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr (fun n => inv_div _ _)
  have hlim : Tendsto (fun n : ℕ => C₃ * ((n : ℝ) * stepVariance (ν n) / B n ^ 2) /
      ((1 - b n) * B n)) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp hT
    have h := (hratio.const_mul C₃).mul hi
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using h
  have hmom : ∀ᶠ n in atTop, (Summable fun k : ℕ => (k : ℝ) ^ 3 * (ν n k).toReal) ∧
      0 < stepVariance (ν n) ∧ 0 < 1 - b n ∧
      stepThirdCentralMoment (ν n) ≤ C₃ * stepVariance (ν n) / (1 - b n) := by
    filter_upwards [hVpos, hε.eventually self_mem_nhdsWithin,
      hε.eventually (Ioo_mem_nhdsGT hs₀), hb] with n hVn hεn hεs hbn
    have h3i := bd_tilt_integrable μ hbn.1 hbn.2 (hθ n) 3
    rw [integrable_pmf_iff] at h3i
    refine ⟨?_, hVn, hεn, ?_⟩
    · apply h3i.congr
      intro k
      change _ = (k : ℝ) ^ 3 * ((tiltedStepLaw μ (Real.log (b n)) (hθ n)) k).toReal
      rw [Real.norm_of_nonneg (by positivity)]
      ring
    · have ht := hthird (1 - b n) hεn hεs.2 (by simpa only [sub_sub_cancel] using hθ n)
      change stepThirdCentralMoment (tiltedStepLaw μ (Real.log (b n)) (hθ n)) ≤
        C₃ * stepVariance (tiltedStepLaw μ (Real.log (b n)) (hθ n)) / (1 - b n)
      simpa only [sub_sub_cancel] using ht
  obtain ⟨P, M, hM, h3, h2, hvar, hP⟩ := bd_exists_scaled_rows hB (by linarith) hratio hmom hlim
  have hxn : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop
      (𝓝 (mean (stepIntegerMeasure μ))) := by
    have h := (tendsto_const_nhds (x := mean (stepIntegerMeasure μ))).add hln
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hx, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [hn]
    field_simp
  have hm : Tendsto (fun n => stepMean (ν n) / B n) atTop (𝓝 0) := by
    apply (hxn.div_atTop hBtop).congr'
    filter_upwards [hmatch] with n hn
    rw [hn]
  exact ⟨hB, hBtop, bd_walk_tendsto_of_rows hB hmatch hM h3 h2 hvar hP hm, hm,
    fun hr hq => bd_initial_window_of_rows hB hmatch h2 hP hm hr hq⟩

end CriticalGaussianBoundary
end BGW.Probability.BridgeConvergence
