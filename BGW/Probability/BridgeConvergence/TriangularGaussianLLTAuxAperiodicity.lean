/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Aperiodicity and compact-uniform convergence

Positive masses at zero and one give a strict characteristic-function bound away from the
origin. A common first-moment bound upgrades pointwise convergence to compact-uniform convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability.RandomWalk

namespace BGW.Probability.BridgeConvergence

/-- The step characteristic function as an integral on the original natural-valued PMF. -/
theorem stepCharFun_apply_pmf (ν : PMF ℕ) (t : ℝ) :
    stepCharFun ν t = ∫ j : ℕ, Complex.exp (t * (j : ℝ) * Complex.I) ∂ν.toMeasure := by
  rw [stepCharFun, integerCharFun, charFun_apply_real, stepIntegerMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [integral_map (measurable_of_countable _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

/-- The step characteristic function as a mass-weighted series. -/
theorem stepCharFun_apply_tsum (ν : PMF ℕ) (t : ℝ) :
    stepCharFun ν t = ∑' j : ℕ, (ν j).toReal * Complex.exp (t * (j : ℝ) * Complex.I) := by
  have hint : Integrable (fun j : ℕ => Complex.exp (t * (j : ℝ) * Complex.I)) ν.toMeasure := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with j
    simp [Complex.norm_exp, Complex.mul_re]
  rw [stepCharFun_apply_pmf, PMF.integral_eq_tsum _ _ hint]
  apply tsum_congr
  intro j
  simp

/-- Every bounded imaginary exponential is integrable against a PMF. -/
theorem integrable_pmf_exp (ν : PMF ℕ) (t : ℝ) :
    Integrable (fun j : ℕ => Complex.exp (t * (j : ℝ) * Complex.I)) ν.toMeasure := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards with j
  simp [Complex.norm_exp, Complex.mul_re]

/-- The real part of the step characteristic function is the expected cosine. -/
theorem stepCharFun_re (ν : PMF ℕ) (t : ℝ) :
    (stepCharFun ν t).re = ∫ j : ℕ, Real.cos (t * (j : ℝ)) ∂ν.toMeasure := by
  rw [stepCharFun_apply_pmf]
  symm
  calc
    (∫ j : ℕ, Real.cos (t * (j : ℝ)) ∂ν.toMeasure) =
        ∫ j : ℕ, (Complex.exp (t * (j : ℝ) * Complex.I)).re ∂ν.toMeasure := by
      apply integral_congr_ae
      filter_upwards with j
      simp [Complex.exp_re, Complex.mul_re]
    _ = _ := integral_re (integrable_pmf_exp ν t)

/-- Positive atoms at zero and one make the lattice law aperiodic away from multiples of `2π`. -/
theorem norm_stepCharFun_lt_one (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    ‖stepCharFun μ t‖ < 1 := by
  have hexp : Complex.exp (t * Complex.I) ≠ 1 := by
    intro he
    rcases Complex.exp_eq_one_iff.mp he with ⟨m, hm⟩
    have hi := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, Complex.intCast_re,
      Complex.intCast_im] at hi
    have hm0 : m = 0 := by
      by_contra hm0
      have hma : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast Int.one_le_abs hm0
      have ht' : t = (m : ℝ) * (2 * Real.pi) := by simpa using hi
      rw [ht', abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) * Real.pi)] at ht
      nlinarith [Real.pi_pos]
    subst m
    simp at hi
    exact ht0 (by simpa using hi)
  have hle : ∀ᵐ j : ℕ ∂μ.toMeasure,
      ‖Complex.exp (t * (j : ℝ) * Complex.I)‖ ≤ (1 : ℝ) := by
    filter_upwards with j
    simp [Complex.norm_exp, Complex.mul_re]
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const hle with h | h
  · have h0 := ae_iff_of_countable.mp h 0 (by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact hμ0)
    have h1 := ae_iff_of_countable.mp h 1 (by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact hμ1)
    have heq : Complex.exp (t * Complex.I) = 1 := by
      simpa using h1.trans h0.symm
    exact (hexp heq).elim
  · rw [stepCharFun_apply_pmf]
    simpa using h

/-- With an integrable first moment, the step characteristic function is Lipschitz. -/
theorem lipschitz_stepCharFun (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ)) ν.toMeasure) :
    LipschitzWith (Real.toNNReal (stepMean ν)) (stepCharFun ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hs := integrable_pmf_exp ν s
  have ht := integrable_pmf_exp ν t
  rw [dist_eq_norm, stepCharFun_apply_pmf, stepCharFun_apply_pmf, ← integral_sub hs ht]
  have hg : Integrable (fun j : ℕ => |s - t| * (j : ℝ)) ν.toMeasure := h1.const_mul _
  calc
    ‖∫ j : ℕ, (Complex.exp (s * (j : ℝ) * Complex.I) -
        Complex.exp (t * (j : ℝ) * Complex.I)) ∂ν.toMeasure‖ ≤
        ∫ j : ℕ, |s - t| * (j : ℝ) ∂ν.toMeasure := by
      apply norm_integral_le_of_norm_le hg
      filter_upwards with j
      rw [show Complex.exp (s * (j : ℝ) * Complex.I) -
          Complex.exp (t * (j : ℝ) * Complex.I) =
          Complex.exp (t * (j : ℝ) * Complex.I) *
            (Complex.exp (Complex.I * ((s - t) * (j : ℝ))) - 1) by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 1
        ring_nf]
      rw [norm_mul]
      have he : ‖Complex.exp (t * (j : ℝ) * Complex.I)‖ = 1 := by
        simp [Complex.norm_exp, Complex.mul_re]
      rw [he, one_mul]
      calc
        ‖Complex.exp (Complex.I * ((s - t) * (j : ℝ))) - 1‖ ≤ ‖(s - t) * (j : ℝ)‖ := by
          simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using
            (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (s - t) * (j : ℝ)))
        _ = |s - t| * (j : ℝ) := by
          simp [Real.norm_eq_abs]
    _ = (Real.toNNReal (stepMean ν) : ℝ) * dist s t := by
      rw [integral_const_mul, PMF.integral_eq_tsum _ _ h1]
      simp only [Real.coe_toNNReal', stepMean, smul_eq_mul, Real.dist_eq]
      rw [max_eq_left (tsum_nonneg (fun j : ℕ => by positivity)), abs_sub_comm]
      have hsum : (∑' j : ℕ, (ν j).toReal * (j : ℝ)) =
          ∑' j : ℕ, (j : ℝ) * (ν j).toReal := by
        apply tsum_congr
        intro j
        ring
      rw [hsum]
      ring


/-- Characteristic functions of vanishing exponential tilts converge pointwise to the base one. -/
theorem tendsto_stepCharFun_tilted (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (t : ℝ) :
    Tendsto (fun n => stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t) atTop
      (𝓝 (stepCharFun μ t)) := by
  have hc : 0 < η / 2 := half_pos hη
  have hev : ∀ᶠ n in atTop, θ n ∈ Set.Icc (-(η / 2)) (η / 2) := by
    have hopen : Set.Ioo (-(η / 2)) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by simp [hc])
    exact hθ.eventually hopen |>.mono (fun n hn => ⟨hn.1.le, hn.2.le⟩)
  have hsum : Summable (fun j : ℕ => polynomialExpFactor 0 (η / 2) *
      Real.exp (η * (j : ℝ)) * (μ j).toReal / (μ 0).toReal) :=
    summable_polynomial_exp μ hη (hμ η ⟨by linarith, le_rfl⟩) 0
  simp_rw [stepCharFun_apply_tsum]
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro j
    have he : Tendsto (fun n => Real.exp (θ n * (j : ℝ))) atTop (𝓝 1) := by
      have h := (hθ.mul_const (j : ℝ)).rexp
      simpa using h
    have hm := tendsto_tiltMass μ hη hμ θ hθ
    have hp : Tendsto (fun n => (tiltedStepLaw μ (θ n) (hθsum n) j).toReal) atTop
        (𝓝 ((μ j).toReal)) := by
      simp_rw [tiltedStepLaw_apply_toReal μ _ _]
      have hd := (he.mul_const ((μ j).toReal)).div hm one_ne_zero
      change Tendsto (fun n => Real.exp (θ n * (j : ℝ)) * (μ j).toReal /
        tiltMass μ (θ n)) atTop (𝓝 (1 * (μ j).toReal / 1)) at hd
      simpa using hd
    exact hp.ofReal.mul_const (Complex.exp (t * (j : ℝ) * Complex.I))
  · filter_upwards [hev] with n hn j
    rw [Complex.norm_mul]
    have he : ‖Complex.exp (t * (j : ℝ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    rw [he, mul_one, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hpow := polynomial_mul_exp_le 0 hc j
    have hθle : θ n * (j : ℝ) ≤ (η / 2) * (j : ℝ) :=
      mul_le_mul_of_nonneg_right hn.2 (Nat.cast_nonneg j)
    have hηarg : (η / 2) * (j : ℝ) + θ n * (j : ℝ) ≤ η * (j : ℝ) := by
      nlinarith
    have hZ := apply_zero_toReal_le_tiltMass μ (θ n) (hθsum n)
    have hm0 : 0 < (μ 0).toReal := ENNReal.toReal_pos hμ0 (PMF.apply_ne_top μ 0)
    have hZpos := tiltMass_pos μ hμ0 (θ n) (hθsum n)
    rw [tiltedStepLaw_apply_toReal μ (θ n) (hθsum n)]
    have hN : Real.exp (θ n * (j : ℝ)) * (μ j).toReal ≤
        polynomialExpFactor 0 (η / 2) * Real.exp (η * (j : ℝ)) * (μ j).toReal := by
      calc
        Real.exp (θ n * (j : ℝ)) * (μ j).toReal =
            (j : ℝ) ^ 0 * Real.exp (θ n * (j : ℝ)) * (μ j).toReal := by simp
        _ ≤ (polynomialExpFactor 0 (η / 2) * Real.exp ((η / 2) * (j : ℝ))) *
            Real.exp (θ n * (j : ℝ)) * (μ j).toReal := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) ENNReal.toReal_nonneg
        _ = polynomialExpFactor 0 (η / 2) *
            Real.exp ((η / 2) * (j : ℝ) + θ n * (j : ℝ)) * (μ j).toReal := by
          rw [Real.exp_add]
          ring
        _ ≤ _ := by
          gcongr
          unfold polynomialExpFactor
          positivity
    calc
      Real.exp (θ n * (j : ℝ)) * (μ j).toReal / tiltMass μ (θ n) ≤
          (polynomialExpFactor 0 (η / 2) * Real.exp (η * (j : ℝ)) * (μ j).toReal) /
            tiltMass μ (θ n) := div_le_div_of_nonneg_right hN hZpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by
        unfold polynomialExpFactor
        positivity) hm0 hZ

/-- Vanishing tilts converge uniformly for their characteristic functions on every compact set. -/
theorem eventually_stepCharFun_tilted_uniformOn_compact (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ K,
      ‖stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t - stepCharFun μ t‖ < ε := by
  let C : ℝ := stepMean μ + 1
  have hC : stepMean μ ≤ C := by dsimp [C]; linarith
  have hevθ : ∀ᶠ n in atTop, θ n ∈ Set.Icc (-(η / 2)) (η / 2) := by
    have hopen : Set.Ioo (-(η / 2)) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by simp [half_pos hη])
    exact hθ.eventually hopen |>.mono (fun n hn => ⟨hn.1.le, hn.2.le⟩)
  have hlim := tendsto_stepMean_tilted μ hη hμ θ hθ hθsum
  have hevC : ∀ᶠ n in atTop, stepMean (tiltedStepLaw μ (θ n) (hθsum n)) ≤ C :=
    hlim.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun _ hn => hn.le
  let P : ℕ → Prop := fun n => θ n ∈ Set.Icc (-(η / 2)) (η / 2) ∧
    stepMean (tiltedStepLaw μ (θ n) (hθsum n)) ≤ C
  have hP : ∀ᶠ n in atTop, P n := hevθ.and hevC
  let G : ℕ → ℝ → ℂ := fun n => if P n then
    stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) else stepCharFun μ
  have h0sum : Summable (fun k : ℕ => Real.exp (0 * (k : ℝ)) * (μ k).toReal) := by
    apply hμ 0
    exact ⟨neg_nonpos.mpr hη.le, hη.le⟩
  have h1μ : Integrable (fun j : ℕ => (j : ℝ)) μ.toMeasure := by
    have hi := integrable_tilted_pow μ hμ0 hη hμ
      (show (0 : ℝ) ∈ Set.Icc (-(η / 2)) (η / 2) by constructor <;> linarith) h0sum 1
    rw [tiltedStepLaw_zero μ h0sum] at hi
    simpa using hi
  have hGlip (n : ℕ) : LipschitzWith (Real.toNNReal C) (G n) := by
    dsimp only [G]
    split_ifs with hn
    · have hi : Integrable (fun j : ℕ => (j : ℝ))
          (tiltedStepLaw μ (θ n) (hθsum n)).toMeasure := by
        simpa using integrable_tilted_pow μ hμ0 hη hμ hn.1 (hθsum n) 1
      exact (lipschitz_stepCharFun _ hi).weaken (Real.toNNReal_mono hn.2)
    · exact (lipschitz_stepCharFun μ h1μ).weaken (Real.toNNReal_mono hC)
  have hGpoint (t : ℝ) : Tendsto (fun n => G n t) atTop (𝓝 (stepCharFun μ t)) := by
    apply (tendsto_stepCharFun_tilted μ hμ0 hη hμ θ hθ hθsum t).congr'
    filter_upwards [hP] with n hn
    simp [G, hn]
  let X := K
  let F : ℕ → X → ℂ := fun n x => G n x
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hK
  have hFeq : Equicontinuous F :=
    (LipschitzWith.uniformEquicontinuous F (Real.toNNReal C) (fun n x y => by
      exact hGlip n x y)).equicontinuous
  have hFpoint : Tendsto F atTop (𝓝 (fun x => stepCharFun μ x)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    exact hGpoint x
  have hu := (hFeq.tendsto_uniformFun_iff_pi atTop (fun x => stepCharFun μ x)).mpr hFpoint
  have hu' : TendstoUniformly F (fun x => stepCharFun μ x) atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.mp hu
  have hev := Metric.tendstoUniformly_iff.mp hu' ε hε
  filter_upwards [hev, hP] with n hn hPn t ht
  have hdist := hn (⟨t, ht⟩ : X)
  dsimp only [F] at hdist
  rw [dist_eq_norm, norm_sub_rev] at hdist
  simpa only [G, hPn, ↓reduceIte] using hdist


/-- Centering does not change the modulus of a characteristic function. -/
theorem norm_centeredStepCharFun (ν : PMF ℕ) (t : ℝ) :
    ‖centeredStepCharFun ν t‖ = ‖stepCharFun ν t‖ := by
  rw [centeredStepCharFun_eq, norm_mul]
  have he : ‖Complex.exp (-t * stepMean ν * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [he, one_mul]

/-- Away from the origin, vanishing tilts have a uniform characteristic-function radius below
one. -/
theorem exists_eventual_stepCharFun_radius (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n in atTop, ∀ t : ℝ,
      a ≤ |t| → |t| ≤ Real.pi →
        ‖stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t‖ ≤ r := by
  let K : Set ℝ := Set.Icc (-Real.pi) (-a) ∪ Set.Icc a Real.pi
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hKne : K.Nonempty := by
    refine ⟨a, Or.inr ?_⟩
    exact ⟨le_rfl, haπ.le⟩
  have hcont : Continuous (fun t => ‖stepCharFun μ t‖) := by
    have : IsProbabilityMeasure (stepIntegerMeasure μ) := by
      unfold stepIntegerMeasure
      infer_instance
    unfold stepCharFun integerCharFun
    fun_prop
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  let q : ℝ := ‖stepCharFun μ x‖
  have hxmem : a ≤ |x| ∧ |x| ≤ Real.pi := by
    rcases hxK with hx | hx
    · have hx0 : x ≤ 0 := hx.2.trans (neg_nonpos.mpr ha.le)
      rw [abs_of_nonpos hx0]
      exact ⟨by simpa using neg_le_neg hx.2, by simpa using neg_le_neg hx.1⟩
    · have hx0 : 0 ≤ x := ha.le.trans hx.1
      rw [abs_of_nonneg hx0]
      exact ⟨hx.1, hx.2⟩
  have hq : q < 1 := by
    apply norm_stepCharFun_lt_one μ hμ0 hμ1
    · intro hx0
      have := hxmem.1
      rw [hx0, abs_zero] at this
      linarith
    · exact hxmem.2.trans_lt (by nlinarith [Real.pi_pos])
  let r : ℝ := (q + 1) / 2
  have hqr : q < r := by dsimp [r]; linarith
  have hr : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by
    have hq0 : 0 ≤ q := norm_nonneg _
    dsimp [r]
    linarith
  have hu := eventually_stepCharFun_tilted_uniformOn_compact μ hμ0 hη hμ θ hθ hθsum
    hK (show 0 < 1 - r by linarith)
  refine ⟨r, hr0, hr, ?_⟩
  filter_upwards [hu] with n hn t hta htπ
  have htK : t ∈ K := by
    by_cases ht0 : 0 ≤ t
    · exact Or.inr ⟨by simpa only [abs_of_nonneg ht0] using hta,
      by simpa only [abs_of_nonneg ht0] using htπ⟩
    · have htneg : t ≤ 0 := le_of_not_ge ht0
      have htπ' := htπ
      have hta' := hta
      rw [abs_of_nonpos htneg] at htπ' hta'
      exact Or.inl ⟨by linarith, by linarith⟩
  have hbase : ‖stepCharFun μ t‖ ≤ q := isMaxOn_iff.mp hxmax t htK
  have hdiff := hn t htK
  apply le_of_lt
  calc
    ‖stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t‖ ≤
        ‖stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t - stepCharFun μ t‖ +
          ‖stepCharFun μ t‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t - stepCharFun μ t)
        (stepCharFun μ t)
    _ < (1 - r) + q := add_lt_add_of_lt_of_le hdiff hbase
    _ = r := by dsimp [r]; ring

end BGW.Probability.BridgeConvergence
