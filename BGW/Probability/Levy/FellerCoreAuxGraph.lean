/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Levy.FellerCoreAuxMollifier
import all BGW.Probability.Levy.FellerCoreAuxGenerator
import all BGW.Probability.Levy.FellerCoreAuxOrbit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Graph approximation by truncation followed by fixed-scale smoothing -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff NNReal Topology ZeroAtInfty

namespace BGW.Probability.Levy.LevyFellerConstruction

open BGW.Probability.Feller

private theorem exists_compact_approx (f : C₀(ℝ, ℝ)) :
    ∃ v : ℕ → C₀(ℝ, ℝ), (∀ n, HasCompactSupport (v n)) ∧ Tendsto v atTop (𝓝 f) := by
  change ∃ v : ℕ → C₀(ℝ, ℝ),
    (∀ n, v n ∈ {g : C₀(ℝ, ℝ) | HasCompactSupport g}) ∧ Tendsto v atTop (𝓝 f)
  apply mem_closure_iff_seq_limit.mp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hε' : (0 : ℝ) < ε / 2 := by positivity
  have hn : Tendsto (fun x : ℝ => ‖f x‖) (cocompact ℝ) (𝓝 0) := by
    simpa using f.zero_at_infty'.norm
  have he : {x : ℝ | ‖f x‖ < ε / 2} ∈ cocompact ℝ := hn (Iio_mem_nhds hε')
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact he 0
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  have hc : HasCompactSupport (fun x => b x * f x) := b.hasCompactSupport.mul_right
  let v : C₀(ℝ, ℝ) := ⟨⟨_, b.continuous.mul f.continuous⟩, hc.is_zero_at_infty⟩
  refine ⟨v, hc, ?_⟩
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt _ (by linarith : ε / 2 < ε)
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change ‖b x * f x - f x‖ ≤ ε / 2
  by_cases hx : x ∈ Metric.closedBall 0 R
  · rw [b.one_of_mem_closedBall hx, one_mul, sub_self, norm_zero]
    positivity
  · have hf : ‖f x‖ < ε / 2 :=
      hr (fun hx' => hx (Metric.closedBall_subset_closedBall (le_max_left _ _) hx'))
    rw [← sub_one_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr b.le_one)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [b.nonneg (x := x)])).trans hf.le

private theorem graphPair_mollify {S : C0FellerSemigroup ℝ} {f g : C₀(ℝ, ℝ)}
    (hf : IsGraphPair S f g) (k : ContDiffBump (0 : ℝ))
    (hcomm : ∀ t f, S.op t (mollify k f) = mollify k (S.op t f)) :
    IsGraphPair S (mollify k f) (mollify k g) := by
  have H := ((mollify k).continuous.tendsto g).comp hf
  refine H.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, map_smul, map_sub, hcomm]

private theorem generatorValue_norm_le (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ x, ‖f x‖ ≤ B) (h₁ : ∀ x, ‖deriv f x‖ ≤ B)
    (h₂ : ∀ x, ‖deriv (deriv f) x‖ ≤ B) (x : ℝ) :
    ‖generatorValue data f x‖ ≤
      ((data.σ : ℝ) ^ 2 / 2 + |data.b| + 2 * ∫ y, min 1 (y ^ 2) ∂data.Pi) * B := by
  have hJ : ‖∫ y, jumpIntegrand f x y ∂data.Pi‖ ≤
      (2 * B) * ∫ y, min 1 (y ^ 2) ∂data.Pi := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hd.2.2.2.const_mul _) (ae_of_all _ fun y => ?_)
    have h := compensated_quadratic_bound hf (Cf := B) (C₂ := B)
      (by simpa only [Real.norm_eq_abs] using h₀)
      (by simpa only [Real.norm_eq_abs] using h₂) x y
    rwa [max_eq_right (by linarith), ← Real.norm_eq_abs] at h
  have hD : 0 ≤ (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 := by positivity
  have hg := mul_le_mul_of_nonneg_left (h₂ x) hD
  have hb := mul_le_mul_of_nonneg_left (h₁ x) (abs_nonneg data.b)
  calc
    _ ≤ ‖(1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * deriv (deriv f) x‖ +
          ‖data.b * deriv f x‖ + ‖∫ y, jumpIntegrand f x y ∂data.Pi‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_mul, Real.norm_of_nonneg hD, norm_mul, Real.norm_eq_abs data.b]
      linarith

private theorem mollifier_generator_bound (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    (k : ContDiffBump (0 : ℝ)) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (hA : ∀ f : C₀(ℝ, ℝ), ContDiff ℝ ∞ (f : ℝ → ℝ) → HasCompactSupport f →
      ∀ x, A f x = generatorValue data f x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : C₀(ℝ, ℝ), HasCompactSupport f → ‖A (mollify k f)‖ ≤ L * ‖f‖ := by
  let a := deriv (k.normed volume)
  let b := deriv a
  have hs : ContDiff ℝ ∞ (k.normed volume) := k.contDiff_normed
  have hc : HasCompactSupport (k.normed volume) := k.hasCompactSupport_normed
  have ha := (continuous_deriv_of_contDiff hs).integrable_of_hasCompactSupport
    (μ := volume) hc.deriv
  have hb := (continuous_secondDeriv_of_contDiff hs).integrable_of_hasCompactSupport
    (μ := volume) hc.deriv.deriv
  let K := 1 + ∫ y, ‖a y‖ + ‖b y‖
  have h1 : 1 ≤ K := by
    exact le_add_of_nonneg_right (integral_nonneg fun _ => add_nonneg (norm_nonneg _)
      (norm_nonneg _))
  have hKa : (∫ y, ‖a y‖) ≤ K := by
    rw [show K = 1 + (∫ y, ‖a y‖ + ‖b y‖) from rfl, integral_add ha.norm hb.norm]
    linarith [integral_nonneg (μ := volume) (f := fun y => ‖b y‖) (fun _ => norm_nonneg _)]
  have hKb : (∫ y, ‖b y‖) ≤ K := by
    rw [show K = 1 + (∫ y, ‖a y‖ + ‖b y‖) from rfl, integral_add ha.norm hb.norm]
    linarith [integral_nonneg (μ := volume) (f := fun y => ‖a y‖) (fun _ => norm_nonneg _)]
  let D := (data.σ : ℝ) ^ 2 / 2 + |data.b| + 2 * ∫ y, min 1 (y ^ 2) ∂data.Pi
  have hD : 0 ≤ D := by
    have h := integral_nonneg (μ := data.Pi) (f := fun y => min 1 (y ^ 2))
      (fun _ => le_min zero_le_one (sq_nonneg _))
    dsimp [D]
    positivity
  refine ⟨D * K, mul_nonneg hD (zero_le_one.trans h1), ?_⟩
  intro f hf
  apply (BoundedContinuousFunction.norm_le_of_nonempty).2
  intro x
  change ‖A (mollify k f) x‖ ≤ _
  rw [hA _ (mollify_smooth k f) (mollify_compact k hf), mul_assoc]
  apply generatorValue_norm_le data hd (mollify_smooth k f)
    (mul_nonneg (zero_le_one.trans h1) (norm_nonneg _))
  · intro y
    rw [mollify_apply]
    refine (convolution_norm_le k.integrable_normed f y).trans ?_
    simp only [Real.norm_of_nonneg (k.nonneg_normed _), k.integral_normed]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · intro y
    rw [deriv_mollify]
    exact (convolution_norm_le ha f y).trans
      (mul_le_mul_of_nonneg_right hKa (norm_nonneg _))
  · intro y
    rw [secondDeriv_mollify]
    exact (convolution_norm_le hb f y).trans
      (mul_le_mul_of_nonneg_right hKb (norm_nonneg _))

private theorem graphPair_sub {S : C0FellerSemigroup ℝ} {f f' g g' : C₀(ℝ, ℝ)}
    (h : IsGraphPair S f g) (h' : IsGraphPair S f' g') :
    IsGraphPair S (f - f') (g - g') := by
  refine h.sub h' |>.congr' (Eventually.of_forall fun t => ?_)
  dsimp
  rw [map_sub]
  have hlin : (S.op t.toNNReal f - f) - (S.op t.toNNReal f' - f') =
      (S.op t.toNNReal f - S.op t.toNNReal f') - (f - f') := by abel
  rw [← hlin]
  exact (smul_sub t⁻¹ (S.op t.toNNReal f - f) (S.op t.toNNReal f' - f')).symm

private theorem graphPair_unique {S : C0FellerSemigroup ℝ} {f g g' : C₀(ℝ, ℝ)}
    (h : IsGraphPair S f g) (h' : IsGraphPair S f g') : g = g' :=
  tendsto_nhds_unique h h'

private theorem mollifier_graph_approx (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (hA : ∀ f : C₀(ℝ, ℝ), ContDiff ℝ ∞ (f : ℝ → ℝ) → HasCompactSupport f →
      ∀ x, A f x = generatorValue data f x)
    (hgen : ∀ f : C₀(ℝ, ℝ), ContDiff ℝ ∞ (f : ℝ → ℝ) → HasCompactSupport f →
      IsGraphPair S f (A f))
    (k : ContDiffBump (0 : ℝ)) (hcomm : ∀ t f, S.op t (mollify k f) = mollify k (S.op t f))
    {f g : C₀(ℝ, ℝ)} (hf : IsGraphPair S f g) :
    ∃ u : ℕ → C₀(ℝ, ℝ), (∀ n, ContDiff ℝ ∞ (u n : ℝ → ℝ) ∧ HasCompactSupport (u n)) ∧
      Tendsto u atTop (𝓝 (mollify k f)) ∧
      Tendsto (fun n => A (u n)) atTop (𝓝 (mollify k g)) := by
  obtain ⟨v, hvc, hv⟩ := exists_compact_approx f
  let u := fun n => mollify k (v n)
  have hu : Tendsto u atTop (𝓝 (mollify k f)) := ((mollify k).continuous.tendsto f).comp hv
  have hus (n : ℕ) : ContDiff ℝ ∞ (u n : ℝ → ℝ) ∧ HasCompactSupport (u n) :=
    ⟨mollify_smooth k _, mollify_compact k (hvc n)⟩
  have hup (n : ℕ) : IsGraphPair S (u n) (A (u n)) := hgen _ (hus n).1 (hus n).2
  obtain ⟨L, hL, hbound⟩ := mollifier_generator_bound data hd k A hA
  have hdist (m n : ℕ) : dist (A (u m)) (A (u n)) ≤ L * dist (v m) (v n) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hc := (hvc m).sub (hvc n)
    have hp : IsGraphPair S (mollify k (v m - v n)) (A (u m) - A (u n)) := by
      rw [map_sub]
      exact graphPair_sub (hup m) (hup n)
    have heq : A (u m) - A (u n) = A (mollify k (v m - v n)) :=
      graphPair_unique hp (hgen _ (mollify_smooth k _) (mollify_compact k hc))
    rw [heq]
    exact hbound _ hc
  have hC : CauchySeq (fun n => A (u n)) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.2
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => hdist p.1 p.2) ?_
    have H := cauchySeq_iff_tendsto_dist_atTop_0.1 hv.cauchySeq
    simpa using H.const_mul L
  obtain ⟨g', hg'⟩ := cauchySeq_tendsto_of_complete hC
  have heq := graphPair_unique (graphPair_limit hu hg' hup) (graphPair_mollify hf k hcomm)
  exact ⟨u, hus, hu, heq ▸ hg'⟩

private theorem generator_graph_dense (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hop : ∀ t f x, S.op t f x = ∫ y, f (x + y) ∂(ν t : Measure ℝ))
    (hA : ∀ f : C₀(ℝ, ℝ), ContDiff ℝ ∞ (f : ℝ → ℝ) → HasCompactSupport f →
      ∀ x, A f x = generatorValue data f x)
    (hgen : ∀ f : C₀(ℝ, ℝ), ContDiff ℝ ∞ (f : ℝ → ℝ) → HasCompactSupport f →
      IsGraphPair S f (A f))
    {f g : C₀(ℝ, ℝ)} (hf : IsGraphPair S f g) :
    ∃ u : ℕ → C₀(ℝ, ℝ), (∀ n, ContDiff ℝ ∞ (u n : ℝ → ℝ) ∧ HasCompactSupport (u n)) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun n => A (u n)) atTop (𝓝 g) := by
  let G : Set (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) :=
    {q | ContDiff ℝ ∞ (q.1 : ℝ → ℝ) ∧ HasCompactSupport q.1 ∧ q.2 = A q.1}
  have hfg : (f, g) ∈ closure G := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k, hkf, hkg⟩ := mollify_approx f g (show 0 < ε / 2 by positivity)
    obtain ⟨u, hu, huf, hug⟩ :=
      mollifier_graph_approx data hd S A hA hgen k (mollify_comm k S ν hop) hf
    have H := (Metric.tendsto_nhds.1 huf (ε / 2) (by positivity)).and
      (Metric.tendsto_nhds.1 hug (ε / 2) (by positivity))
    obtain ⟨n, hn₁, hn₂⟩ := H.exists
    refine ⟨(u n, A (u n)), ⟨(hu n).1, (hu n).2, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · have H := (dist_triangle (u n) (mollify k f) f).trans_lt (add_lt_add hn₁ hkf)
      simpa [dist_comm f (u n)] using H
    · have H := (dist_triangle (A (u n)) (mollify k g) g).trans_lt (add_lt_add hn₂ hkg)
      simpa [dist_comm g (A (u n))] using H
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hfg
  refine ⟨fun n => (q n).1, fun n => ⟨(hq n).1, (hq n).2.1⟩,
    (continuous_fst.tendsto (f, g)).comp hlim, ?_⟩
  exact ((continuous_snd.tendsto (f, g)).comp hlim).congr'
    (Eventually.of_forall fun n => (hq n).2.2)

end BGW.Probability.Levy.LevyFellerConstruction
