/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.LaplaceUniqueness
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Continuity of probability laws under Laplace convergence

This module proves `exists_tendsto_of_exponential_laplace_limit` and
`tendsto_of_exponential_laplace_limit_of_laplace_eq`. It also provides the truncation argument,
finite-product exponential integral identity, and two-sided exponential tightness used in the proof.

Ported from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), modules StableLaplace and
StableLaplaceAux. Besides namespace and import changes, the truncation helpers are renamed
(`truncExp` to `laplaceTruncExp`, and its lemmas accordingly), and `measureReal_lower_tail_le`
drops an unused probability-measure argument. Helpers that are `private` in the source are public
here for reuse in later nodes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace BGW.Probability

noncomputable section

/-- Truncation of `x ↦ exp (-s * x)` at the level `k + 1`. -/
noncomputable def laplaceTruncExp (s : ℝ) (k : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => min (Real.exp (-s * x)) ((k : ℝ) + 1))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).min continuous_const)
    ((k : ℝ) + 1) (fun x => by
      rw [Real.norm_of_nonneg (le_min (Real.exp_nonneg _) (by positivity))]
      exact min_le_right _ _)

/-- Evaluating `laplaceTruncExp s k` gives the minimum of `Real.exp (-s * x)` and `k + 1`. -/
theorem laplaceTruncExp_apply (s : ℝ) (k : ℕ) (x : ℝ) :
    laplaceTruncExp s k x = min (Real.exp (-s * x)) ((k : ℝ) + 1) := rfl

/-- The truncated exponential `laplaceTruncExp s k` is nonnegative at every real point. -/
theorem laplaceTruncExp_nonneg (s : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ laplaceTruncExp s k x := by
  rw [laplaceTruncExp_apply]
  exact le_min (Real.exp_nonneg _) (by positivity)

/-- Truncating the exponential at `k + 1` has error at most
`Real.exp (-(2 * s) * x) / (k + 1)`. -/
theorem exp_sub_laplaceTruncExp_le (s : ℝ) (k : ℕ) (x : ℝ) :
    Real.exp (-s * x) - laplaceTruncExp s k x ≤ Real.exp (-(2 * s) * x) / ((k : ℝ) + 1) := by
  have hR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hF2 : Real.exp (-(2 * s) * x) = Real.exp (-s * x) ^ 2 := by
    have h := Real.exp_nat_mul (-s * x) 2
    push_cast at h
    rw [← h]
    congr 1
    ring
  rw [hF2, laplaceTruncExp_apply, le_div_iff₀ hR]
  set F := Real.exp (-s * x)
  set R := (k : ℝ) + 1
  rcases le_total F R with h | h
  · rw [min_eq_left h]
    simp only [sub_self, zero_mul]
    positivity
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (F - R / 2), sq_nonneg R]

/-- Weak limits inherit the limiting negative Laplace transform, including integrability. -/
theorem laplace_eq_of_exponential_tendsto {Λ : ℝ → ℝ} {P : ℕ → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hPQ : Tendsto P atTop (𝓝 Q))
    (hL : ∀ s : ℝ, 0 < s → Tendsto
      (fun n => ∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)) atTop
      (𝓝 (Real.exp (Λ s))))
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
      ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (Λ s) := by
  have hint : ∀ t : ℝ, 0 < t →
      ∀ᶠ n in atTop, Integrable (fun x : ℝ => Real.exp (-t * x)) (P n : Measure ℝ) := by
    intro t ht
    filter_upwards [(hL t ht).eventually_ne (Real.exp_pos _).ne'] with n hn
    by_contra h
    exact hn (integral_undef h)
  let E := Real.exp (Λ s)
  let D := Real.exp (Λ (2 * s)) + 1
  have hD2 : ∀ᶠ n in atTop,
      ∫ x, Real.exp (-(2 * s) * x) ∂(P n : Measure ℝ) ≤ D :=
    ((hL (2 * s) (by positivity)).eventually
      (gt_mem_nhds (by simp [D] : Real.exp (Λ (2 * s)) < D))).mono fun n hn => hn.le
  have hconv : ∀ k : ℕ,
      Tendsto (fun n => ∫ x, laplaceTruncExp s k x ∂(P n : Measure ℝ)) atTop
        (𝓝 (∫ x, laplaceTruncExp s k x ∂(Q : Measure ℝ))) :=
    fun k => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hPQ (laplaceTruncExp s k)
  have hgint : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ),
      Integrable (laplaceTruncExp s k) μ := fun μ _ k => (laplaceTruncExp s k).integrable μ
  have hup : ∀ k : ℕ, ∫ x, laplaceTruncExp s k x ∂(Q : Measure ℝ) ≤ E := by
    intro k
    refine le_of_tendsto_of_tendsto (hconv k) (hL s hs) ?_
    filter_upwards [hint s hs] with n hn
    exact integral_mono (hgint _ k) hn (fun x => min_le_left _ _)
  have hlow : ∀ k : ℕ,
      E - D / ((k : ℝ) + 1) ≤ ∫ x, laplaceTruncExp s k x ∂(Q : Measure ℝ) := by
    intro k
    refine le_of_tendsto_of_tendsto ((hL s hs).sub_const _) (hconv k) ?_
    filter_upwards [hint s hs, hint (2 * s) (by positivity), hD2] with n h1 h2 h3
    have hmono := integral_mono (h1.sub (hgint _ k)) (h2.div_const _)
      (exp_sub_laplaceTruncExp_le s k)
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub h1 (hgint _ k), integral_div] at hmono
    have h4 : (∫ x, Real.exp (-(2 * s) * x) ∂(P n : Measure ℝ)) / ((k : ℝ) + 1) ≤
        D / ((k : ℝ) + 1) := div_le_div_of_nonneg_right h3 (by positivity)
    linarith
  have hFint : Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) := by
    refine integrable_of_tendsto (G := fun k x => laplaceTruncExp s k x) ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (-s * x))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      rw [laplaceTruncExp_apply, min_eq_left (by linarith)]
    · exact fun k => (laplaceTruncExp s k).continuous.aestronglyMeasurable
    · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := E)) ?_
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hgint _ k)]
      apply ENNReal.ofReal_le_ofReal
      have hnorm : ∫ x, ‖laplaceTruncExp s k x‖ ∂(Q : Measure ℝ) =
          ∫ x, laplaceTruncExp s k x ∂(Q : Measure ℝ) :=
        integral_congr_ae (Eventually.of_forall fun x =>
          Real.norm_of_nonneg (laplaceTruncExp_nonneg s k x))
      rw [hnorm]
      exact hup k
  have hmt := integral_tendsto_of_tendsto_of_monotone (μ := (Q : Measure ℝ))
    (f := fun k x => laplaceTruncExp s k x) (F := fun x => Real.exp (-s * x))
    (fun k => hgint _ k) hFint
    (Eventually.of_forall fun x k l hkl => by
      simp only [laplaceTruncExp_apply]
      refine min_le_min le_rfl ?_
      have h : (k : ℝ) ≤ l := by exact_mod_cast hkl
      linarith)
    (Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (-s * x))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      rw [laplaceTruncExp_apply, min_eq_left (by linarith)])
  have hlim0 : Tendsto (fun k : ℕ => D / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hsq : Tendsto (fun k : ℕ => ∫ x, laplaceTruncExp s k x ∂(Q : Measure ℝ)) atTop
      (𝓝 E) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
    simpa using (tendsto_const_nhds (x := E)).sub hlim0
  exact ⟨hFint, tendsto_nhds_unique hmt hsq⟩

/-- Laplace transforms factor over finite independent products. -/
theorem integral_exp_sum_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (c : ι → ℝ) (s : ℝ) :
    (∫ x : ι → ℝ, Real.exp (-s * ∑ i, c i * x i) ∂Measure.pi μ) =
      ∏ i, ∫ x, Real.exp (-s * c i * x) ∂μ i := by
  rw [show (fun x : ι → ℝ => Real.exp (-s * ∑ i, c i * x i)) =
    (fun x : ι → ℝ => ∏ i, Real.exp (-s * c i * x i)) by
      funext x
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring]
  exact integral_fintype_prod_eq_prod (fun i => Real.exp ∘ fun x : ℝ => -s * c i * x)

/-- For `s > 0`, an integrable negative exponential moment bounds the lower tail `x < -R`
by `Real.exp (-s * R)` times that moment. -/
lemma measureReal_lower_tail_le {μ : Measure ℝ}
    {s R : ℝ} (hs : 0 < s)
    (hint : Integrable (fun x : ℝ => Real.exp (-s * x)) μ) :
    μ.real {x : ℝ | x < -R} ≤ Real.exp (-s * R) * ∫ x, Real.exp (-s * x) ∂μ := by
  let f : ℝ → ℝ := fun x => Real.exp (-s * R) * Real.exp (-s * x)
  have hf : Integrable f μ := hint.const_mul _
  have hle : ∀ x ∈ {x : ℝ | x < -R}, 1 ≤ f x := by
    intro x hx
    dsimp [f]
    rw [← Real.exp_zero, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp at hx
    nlinarith
  have h := hf.measure_le_integral (Eventually.of_forall fun x => by positivity) hle
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hL : 0 ≤ ∫ x, Real.exp (-s * x) ∂μ :=
    integral_nonneg (fun x => (Real.exp_pos _).le)
  rw [show (∫ x, f x ∂μ) = Real.exp (-s * R) * ∫ x, Real.exp (-s * x) ∂μ by
    exact integral_const_mul _ _] at hr
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) hL)] at hr
  simpa only [measureReal_def, integral_const_mul, f, neg_mul] using hr

/-- The integral of `(1 - Real.exp (-s * x)) ^ 2` expands as `1 - 2 L(s) + L(2 * s)`,
where `L` denotes the negative Laplace transform, under the required integrability hypotheses. -/
lemma integral_sq_one_sub_exp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hint : Integrable (fun x : ℝ => Real.exp (-s * x)) μ)
    (hint2 : Integrable (fun x : ℝ => Real.exp (-(2 * s) * x)) μ) :
    (∫ x, (1 - Real.exp (-s * x)) ^ 2 ∂μ) =
      1 - 2 * (∫ x, Real.exp (-s * x) ∂μ) + ∫ x, Real.exp (-(2 * s) * x) ∂μ := by
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  have heq : (fun x : ℝ => (1 - Real.exp (-s * x)) ^ 2) =
      fun x : ℝ => 1 - 2 * Real.exp (-s * x) + Real.exp (-(2 * s) * x) := by
    funext x
    rw [show -(2 * s) * x = (-s * x) + (-s * x) by ring, Real.exp_add]
    ring
  rw [heq]
  calc
    (∫ x, 1 - 2 * Real.exp (-s * x) + Real.exp (-(2 * s) * x) ∂μ) =
        (∫ x, 1 - 2 * Real.exp (-s * x) ∂μ) +
          ∫ x, Real.exp (-(2 * s) * x) ∂μ := by
      apply integral_add
      · exact hconst.sub (hint.const_mul 2)
      · exact hint2
    _ = _ := by
      rw [integral_sub hconst (hint.const_mul 2), integral_const_mul]
      simp

/-- For positive `s` and `R`, the upper tail `R < x` is bounded by the integral of
`(1 - Real.exp (-s * x)) ^ 2` divided by `(1 - Real.exp (-s * R)) ^ 2`. -/
lemma measureReal_upper_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hint : Integrable (fun x : ℝ => Real.exp (-s * x)) μ)
    (hint2 : Integrable (fun x : ℝ => Real.exp (-(2 * s) * x)) μ) :
    μ.real {x : ℝ | R < x} ≤
      (1 - 2 * (∫ x, Real.exp (-s * x) ∂μ) + ∫ x, Real.exp (-(2 * s) * x) ∂μ) /
        (1 - Real.exp (-s * R)) ^ 2 := by
  let C : ℝ := Real.exp (-s * R)
  have hC : C < 1 := by
    dsimp [C]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < (1 - C) ^ 2 := sq_pos_of_pos (by linarith)
  let f : ℝ → ℝ := fun x => (1 - Real.exp (-s * x)) ^ 2 / (1 - C) ^ 2
  have hf : Integrable f μ := by
    have hsq : Integrable (fun x : ℝ => (1 - Real.exp (-s * x)) ^ 2) μ := by
      have h := ((integrable_const (1 : ℝ)).sub (hint.const_mul 2)).add hint2
      convert h using 1
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [show -(2 * s) * x = (-s * x) + (-s * x) by ring, Real.exp_add]
      ring
    exact hsq.div_const _
  have hle : ∀ x ∈ {x : ℝ | R < x}, 1 ≤ f x := by
    intro x hx
    dsimp [f]
    rw [le_div_iff₀ hd]
    have hE : Real.exp (-s * x) ≤ C := by
      apply Real.exp_le_exp.mpr
      dsimp at hx
      nlinarith
    nlinarith [sq_nonneg (Real.exp (-s * x) - C)]
  have h := hf.measure_le_integral (Eventually.of_forall fun x => by positivity) hle
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal
    (integral_nonneg_of_ae (Eventually.of_forall fun x => by positivity))] at hr
  change μ.real {x : ℝ | R < x} ≤ ∫ x, f x ∂μ at hr
  rw [show (∫ x, f x ∂μ) =
      (1 - 2 * (∫ x, Real.exp (-s * x) ∂μ) + ∫ x, Real.exp (-(2 * s) * x) ∂μ) /
        (1 - C) ^ 2 by
    dsimp [f]
    rw [integral_div, integral_sq_one_sub_exp hint hint2]] at hr
  exact hr

/-- The measure of `R < ‖x‖` is bounded by the sum of the lower- and upper-tail
exponential estimates. -/
lemma measureReal_norm_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hint : Integrable (fun x : ℝ => Real.exp (-s * x)) μ)
    (hint2 : Integrable (fun x : ℝ => Real.exp (-(2 * s) * x)) μ) :
    μ.real {x : ℝ | R < ‖x‖} ≤ Real.exp (-s * R) * ∫ x, Real.exp (-s * x) ∂μ +
      (1 - 2 * (∫ x, Real.exp (-s * x) ∂μ) + ∫ x, Real.exp (-(2 * s) * x) ∂μ) /
        (1 - Real.exp (-s * R)) ^ 2 := by
  have hsub : {x : ℝ | R < ‖x‖} ⊆ {x : ℝ | x < -R} ∪ {x : ℝ | R < x} := by
    intro x hx
    change R < |x| at hx
    rcases abs_cases x with h | h
    · right
      change R < x
      rwa [h.1] at hx
    · left
      change x < -R
      rw [h.1] at hx
      linarith
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans <|
    (measureReal_union_le _ _).trans <|
      add_le_add (measureReal_lower_tail_le hs hint) (measureReal_upper_tail_le hs hR hint hint2)

/-- Under convergence to a right-continuous exponential Laplace limit with value `1` at
zero, some norm cutoff makes the tails of `P n` eventually at most `ε`. -/
lemma exists_eventual_norm_tail_bound {Λ : ℝ → ℝ} (hΛ0 : Λ 0 = 0)
    (hΛcont : ContinuousWithinAt (fun s => Real.exp (Λ s)) (Set.Ioi 0) 0)
    (P : ℕ → ProbabilityMeasure ℝ)
    (hL : ∀ s : ℝ, 0 < s → Tendsto
      (fun n => ∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)) atTop
      (𝓝 (Real.exp (Λ s))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℝ), 0 < R ∧
      ∀ n ≥ N, (P n : Measure ℝ).real {x | R < ‖x‖} ≤ ε := by
  have hmul : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Continuous (fun s : ℝ => 2 * s) := by fun_prop
      convert (h.tendsto 0).mono_left nhdsWithin_le_nhds using 1 ; norm_num
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < 2 * s
      change 0 < s at hs
      positivity
  have hF : Tendsto
      (fun s : ℝ => 1 - 2 * Real.exp (Λ s) + Real.exp (Λ (2 * s)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hΛcont.const_mul 2) |>.add
      ((show Tendsto (fun s => Real.exp (Λ s)) (𝓝[>] 0) (𝓝 (Real.exp (Λ 0))) from
        hΛcont).comp hmul)
    convert h using 1 <;> simp [hΛ0] ; ring
  have hE : Tendsto (fun s : ℝ => Real.exp (Λ s)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Real.exp (Λ 0) = 1 := by rw [hΛ0, Real.exp_zero]
    have hc : Tendsto (fun s : ℝ => Real.exp (Λ s)) (𝓝[>] 0)
        (𝓝 (Real.exp (Λ 0))) := hΛcont
    exact h0 ▸ hc
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧
      |1 - 2 * Real.exp (Λ s) + Real.exp (Λ (2 * s))| < ε / 8 ∧
      1 / 2 < Real.exp (Λ s) ∧ Real.exp (Λ s) < 2 := by
    filter_upwards [self_mem_nhdsWithin,
      hF.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8)),
      hE.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2))]
      with s hs hFs hEs
    refine ⟨hs, ?_, hEs⟩
    rw [Real.dist_eq, sub_zero] at hFs
    exact hFs
  obtain ⟨s, hs, hFs, hEs1, hEs2⟩ := hnear.exists
  let F : ℝ → ℝ := fun t => 1 - 2 * Real.exp (Λ t) + Real.exp (Λ (2 * t))
  have hFn : Tendsto (fun n => 1 - 2 * (∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)) +
      ∫ x, Real.exp (-(2 * s) * x) ∂(P n : Measure ℝ)) atTop (𝓝 (F s)) := by
    exact (tendsto_const_nhds.sub ((hL s hs).const_mul 2)).add (hL (2 * s) (by positivity))
  let L1 : ℕ → ℝ := fun n => ∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)
  let L2 : ℕ → ℝ := fun n => ∫ x, Real.exp (-(2 * s) * x) ∂(P n : Measure ℝ)
  have hint : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      Integrable (fun x : ℝ => Real.exp (-t * x)) (P n : Measure ℝ) := by
    intro t ht
    filter_upwards [(hL t ht).eventually_ne (Real.exp_pos _).ne'] with n hn
    by_contra h
    exact hn (integral_undef h)
  have hRlim : Tendsto (fun R : ℝ => Real.exp (-s * R)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hs).mpr tendsto_id)
  have hδ : 0 < min (1 / 4 : ℝ) (ε / 8) := lt_min (by norm_num) (by positivity)
  obtain ⟨R, hR, hCR⟩ : ∃ R : ℝ, 0 < R ∧ Real.exp (-s * R) < min (1 / 4) (ε / 8) := by
    have hev := (eventually_gt_atTop (0 : ℝ)).and
      (hRlim.eventually (Metric.ball_mem_nhds 0 hδ))
    rcases hev.exists with ⟨R, hR, hC⟩
    exact ⟨R, hR, by simpa [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] using hC⟩
  have hn : ∀ᶠ n in atTop, L1 n < 2 ∧
      |1 - 2 * L1 n + L2 n - F s| < ε / 8 := by
    filter_upwards [(hL s hs).eventually (Iio_mem_nhds hEs2),
      hFn.eventually (Metric.ball_mem_nhds (F s) (by positivity : 0 < ε / 8))] with n h1 h2
    exact ⟨h1, by simpa [Real.dist_eq, L1, L2] using h2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hint s hs).and ((hint (2 * s) (by positivity)).and hn))
  refine ⟨N, R, hR, fun n hn => ?_⟩
  have hi := hN n hn
  have htail := measureReal_norm_tail_le (μ := (P n : Measure ℝ)) hs hR hi.1 hi.2.1
  have hnum : 0 ≤ 1 - 2 * L1 n + L2 n := by
    rw [show 1 - 2 * L1 n + L2 n = ∫ x, (1 - Real.exp (-s * x)) ^ 2 ∂(P n : Measure ℝ) by
      exact (integral_sq_one_sub_exp hi.1 hi.2.1).symm]
    positivity
  have hnum_lt : 1 - 2 * L1 n + L2 n < ε / 4 := by
    have habs := hi.2.2.2
    rw [abs_lt] at habs
    have hF' : F s < ε / 8 := by
      have h := abs_lt.mp hFs
      exact h.2
    dsimp [F] at hF'
    linarith
  have hden : 1 / 2 ≤ (1 - Real.exp (-s * R)) ^ 2 := by
    have hC : Real.exp (-s * R) < 1 / 4 := lt_of_lt_of_le hCR (min_le_left _ _)
    nlinarith [Real.exp_pos (-s * R)]
  have hdenpos : 0 < (1 - Real.exp (-s * R)) ^ 2 := by nlinarith
  calc
    (P n : Measure ℝ).real {x | R < ‖x‖} ≤
        Real.exp (-s * R) * L1 n + (1 - 2 * L1 n + L2 n) /
          (1 - Real.exp (-s * R)) ^ 2 := htail
    _ ≤ Real.exp (-s * R) * 2 + (1 - 2 * L1 n + L2 n) / (1 / 2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hi.2.2.1.le (Real.exp_nonneg _)
      · exact div_le_div₀ hnum le_rfl (by norm_num) hden
    _ ≤ ε := by
      have hC : Real.exp (-s * R) < ε / 8 := lt_of_lt_of_le hCR (min_le_right _ _)
      linarith

/-- Every finite initial segment of a sequence of probability measures is tight. -/
lemma isTightMeasureSet_finite_prefix (P : ℕ → ProbabilityMeasure ℝ) (N : ℕ) :
    IsTightMeasureSet ((fun n => (P n : Measure ℝ)) '' {n | n < N}) := by
  induction N with
  | zero =>
      have hsub : ((fun n => (P n : Measure ℝ)) '' {n | n < 0}) ⊆ {(0 : Measure ℝ)} := by
        simp
      exact isTightMeasureSet_singleton.subset hsub
  | succ N ih =>
      apply (ih.union (isTightMeasureSet_singleton (μ := (P N : Measure ℝ)))).subset
      intro μ hμ
      rcases hμ with ⟨n, hn, rfl⟩
      simp only [Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq] at hn
      rcases hn with hn | rfl
      · exact Or.inl ⟨n, hn, rfl⟩
      · exact Or.inr rfl

/-- Convergence of negative Laplace transforms to a right-continuous exponential limit
with value `1` at zero implies tightness of the full sequence of laws. -/
theorem isTightMeasureSet_range_of_exponential_laplace_limit
    {Λ : ℝ → ℝ} (hΛ0 : Λ 0 = 0)
    (hΛcont : ContinuousWithinAt (fun s => Real.exp (Λ s)) (Set.Ioi 0) 0)
    (P : ℕ → ProbabilityMeasure ℝ)
    (hL : ∀ s : ℝ, 0 < s → Tendsto
      (fun n => ∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)) atTop
      (𝓝 (Real.exp (Λ s)))) :
    IsTightMeasureSet (Set.range fun n => (P n : Measure ℝ)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ∞
  · subst ε
    exact ⟨∅, isCompact_empty, by simp⟩
  have hεr : 0 < ε.toReal / 2 :=
    half_pos (ENNReal.toReal_pos hε.ne' hεtop)
  have hhalf : ε / 2 = ENNReal.ofReal (ε.toReal / 2) := by
    simp [ENNReal.ofReal_div_of_pos, hεtop]
  have hhalfpos : 0 < ε / 2 := by
    rw [hhalf]
    exact ENNReal.ofReal_pos.mpr hεr
  have hhalfle : ε / 2 ≤ ε := by
    rw [hhalf, ← ENNReal.ofReal_toReal hεtop]
    apply ENNReal.ofReal_le_ofReal
    have hnonneg : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal hnonneg]
    linarith
  obtain ⟨N, R, _hR, htail⟩ := exists_eventual_norm_tail_bound hΛ0 hΛcont P hL hεr
  let S₀ : Set (Measure ℝ) := (fun n => (P n : Measure ℝ)) '' {n | n < N}
  have hS₀ : IsTightMeasureSet S₀ := isTightMeasureSet_finite_prefix P N
  obtain ⟨K, hK, hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hS₀
    (ε / 2) hhalfpos
  refine ⟨K ∪ Metric.closedBall 0 R, hK.union (isCompact_closedBall _ _), ?_⟩
  rintro μ ⟨n, rfl⟩
  have hcomp : (Metric.closedBall (0 : ℝ) R)ᶜ = {x : ℝ | R < ‖x‖} := by
    ext x
    simp [Metric.mem_closedBall, dist_eq_norm]
  by_cases hn : n < N
  · rw [compl_union]
    exact (measure_mono Set.inter_subset_left).trans (hKμ _ ⟨n, hn, rfl⟩ |>.trans hhalfle)
  · have hn' : N ≤ n := Nat.le_of_not_gt hn
    rw [compl_union]
    apply (measure_mono Set.inter_subset_right).trans
    apply le_trans _ hhalfle
    rw [hcomp, ← ENNReal.ofReal_toReal (measure_ne_top (P n : Measure ℝ) _)]
    calc
      ENNReal.ofReal ((P n : Measure ℝ) {x : ℝ | R < ‖x‖}).toReal ≤
          ENNReal.ofReal (ε.toReal / 2) := by
        apply ENNReal.ofReal_le_ofReal
        exact htail n hn'
      _ = ε / 2 := hhalf.symm

/-- Existence and identification of a weak limit from negative exponential moments. -/
theorem exists_tendsto_of_exponential_laplace_limit
    (Λ : ℝ → ℝ) (hΛ0 : Λ 0 = 0)
    (hΛcont : ContinuousWithinAt (fun s => Real.exp (Λ s)) (Set.Ioi 0) 0)
    (P : ℕ → ProbabilityMeasure ℝ)
    (hL : ∀ s : ℝ, 0 < s → Tendsto
      (fun n => ∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)) atTop
      (𝓝 (Real.exp (Λ s)))) :
    ∃ Q : ProbabilityMeasure ℝ, Tendsto P atTop (𝓝 Q) ∧
      ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (Λ s) := by
  have htight : IsTightMeasureSet
      {((P' : ProbabilityMeasure ℝ) : Measure ℝ) | P' ∈ Set.range P} := by
    rw [show {((P' : ProbabilityMeasure ℝ) : Measure ℝ) | P' ∈ Set.range P} =
        Set.range (fun n => (P n : Measure ℝ)) by
      ext μ
      constructor
      · rintro ⟨P', ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨P n, ⟨n, rfl⟩, rfl⟩]
    exact isTightMeasureSet_range_of_exponential_laplace_limit hΛ0 hΛcont P hL
  have hK : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet htight
  have hmem : ∀ n, P n ∈ closure (Set.range P) := fun n => subset_closure ⟨n, rfl⟩
  have hsub : ∀ (φ : ℕ → ℕ) (Q : ProbabilityMeasure ℝ), Tendsto φ atTop atTop →
      Tendsto (fun n => P (φ n)) atTop (𝓝 Q) →
      ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (Λ s) :=
    fun φ Q hφ hQ s hs =>
      laplace_eq_of_exponential_tendsto hQ (fun t ht => (hL t ht).comp hφ) hs
  obtain ⟨Q, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hQL := hsub φ Q hφ.tendsto_atTop hlim
  refine ⟨Q, ?_, hQL⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨Q', -, ψ, hψ, hlim'⟩ := hK.tendsto_subseq (x := fun n => P (ns n))
    (fun n => hmem _)
  have hQ'L := hsub (ns ∘ ψ) Q' (hns.comp hψ.tendsto_atTop) hlim'
  have hQQ : (Q' : Measure ℝ) = (Q : Measure ℝ) :=
    measure_eq_of_laplace_eq_Ioi (fun s hs => (hQ'L s hs).1) (fun s hs => (hQL s hs).1)
      (fun s hs => (hQ'L s hs).2.trans (hQL s hs).2.symm)
  have hQeq : Q' = Q := ProbabilityMeasure.toMeasure_injective hQQ
  exact ⟨ψ, hQeq ▸ hlim'⟩

/-- Known-limit form of exponential Laplace convergence. -/
theorem tendsto_of_exponential_laplace_limit_of_laplace_eq
    (Λ : ℝ → ℝ) (hΛ0 : Λ 0 = 0)
    (hΛcont : ContinuousWithinAt (fun s => Real.exp (Λ s)) (Set.Ioi 0) 0)
    (P : ℕ → ProbabilityMeasure ℝ)
    (hL : ∀ s : ℝ, 0 < s → Tendsto
      (fun n => ∫ x, Real.exp (-s * x) ∂(P n : Measure ℝ)) atTop
      (𝓝 (Real.exp (Λ s))))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) ν)
    (hνL : ∀ s : ℝ, 0 < s → ∫ x, Real.exp (-s * x) ∂ν = Real.exp (Λ s)) :
    Tendsto P atTop (𝓝 (⟨ν, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨Q, hPQ, hQL⟩ := exists_tendsto_of_exponential_laplace_limit Λ hΛ0 hΛcont P hL
  have hmeasure : (Q : Measure ℝ) = ν := measure_eq_of_laplace_eq_Ioi
    (fun s hs => (hQL s hs).1) hint (fun s hs => (hQL s hs).2.trans (hνL s hs).symm)
  have hQ : Q = (⟨ν, inferInstance⟩ : ProbabilityMeasure ℝ) :=
    ProbabilityMeasure.toMeasure_injective hmeasure
  exact hQ ▸ hPQ

end
end BGW.Probability
