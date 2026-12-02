/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.PathLawConvergenceAuxCore
import all BGW.Probability.Feller.PathLawConvergenceAuxProperMetric
import BGW.Probability.Feller.SemigroupConvergence
import BGW.Skorokhod.PolishTightness
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-!
# Semigroup estimates for Feller path-law control

Strong convergence makes the short-time error uniformly small and keeps each compact-time orbit
uniformly small off a compact set. The conservative terminal law supplies cutoffs with expectation
arbitrarily close to one.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty CompactlySupported

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E]

private theorem eventually_small_time (S : ℕ → C0FellerSemigroup E)
    (Slimit : C0FellerSemigroup E) (hS : StrongC0ConvergenceOnCompactTime S Slimit)
    (f : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n in atTop, ∀ t ≤ δ, dist ((S n).op t f) f < ε := by
  have hlim : Tendsto (fun t => Slimit.op t f) (𝓝 0) (𝓝 f) := by
    have h := (Slimit.stronglyContinuous f).tendsto 0
    rw [Slimit.op_zero, ContinuousLinearMap.id_apply] at h
    exact h
  obtain ⟨d, hd, hsmall⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  let δ : ℝ≥0 := ⟨d / 2, (half_pos hd).le⟩
  refine ⟨δ, half_pos hd, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hS f δ) (ε / 2) (half_pos hε)]
    with n hn t ht
  have ht' : dist t 0 < d := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
    rw [abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2)]
    exact (show (t : ℝ) ≤ d / 2 from ht).trans_lt (half_lt_self hd)
  calc
    dist ((S n).op t f) f ≤
        dist ((S n).op t f) (Slimit.op t f) + dist (Slimit.op t f) f := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
      (by rw [dist_comm]; exact hn t ⟨zero_le, ht⟩) (hsmall ht')
    _ = ε := add_halves ε

private theorem eventually_small_squared_increment (S : ℕ → C0FellerSemigroup E)
    (Slimit : C0FellerSemigroup E) (hS : StrongC0ConvergenceOnCompactTime S Slimit)
    (f : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n in atTop, ∀ t ≤ δ, ∀ y,
      |(S n).op t (f * f) y - 2 * f y * (S n).op t f y + (f y) ^ 2| < ε := by
  have hnorm : 0 ≤ ‖f‖ := norm_nonneg _
  have hC : 0 < 1 + 2 * ‖f‖ := by positivity
  obtain ⟨d₁, hd₁, h₁⟩ := eventually_small_time S Slimit hS (f * f) (half_pos hε)
  obtain ⟨d₂, hd₂, h₂⟩ := eventually_small_time S Slimit hS f (div_pos (half_pos hε) hC)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂ t ht y
  have heval (a b : C₀(E, ℝ)) : |a y - b y| ≤ dist a b := by
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := a.toBCF) (g := b.toBCF) y
  have hy : |f y| ≤ ‖f‖ := by
    rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact f.toBCF.norm_coe_le_norm y
  have hb₁ : |(S n).op t (f * f) y - f y * f y| < ε / 2 :=
    (heval _ (f * f)).trans_lt (hn₁ _ (ht.trans (min_le_left _ _)))
  have hb₂ := (heval ((S n).op t f) f).trans_lt (hn₂ _ (ht.trans (min_le_right _ _)))
  have hmul : 2 * ‖f‖ * |(S n).op t f y - f y| ≤ ε / 2 := by
    have hbound := (le_div_iff₀ hC).mp hb₂.le
    nlinarith [abs_nonneg ((S n).op t f y - f y)]
  calc
    |(S n).op t (f * f) y - 2 * f y * (S n).op t f y + (f y) ^ 2| =
        |((S n).op t (f * f) y - f y * f y) + (-2 * f y) * ((S n).op t f y - f y)| :=
      congrArg abs (by ring)
    _ ≤ |(S n).op t (f * f) y - f y * f y| + 2 * ‖f‖ * |(S n).op t f y - f y| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg]
      gcongr
    _ < ε := by linarith

private theorem compact_uniform_tail (S : ℕ → C0FellerSemigroup E)
    (Slimit : C0FellerSemigroup E) (hS : StrongC0ConvergenceOnCompactTime S Slimit)
    (f : C₀(E, ℝ)) (u : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧
      ∀ᶠ n in atTop, ∀ t ≤ u, ∀ y ∉ K, |(S n).op t f y| < ε := by
  let A := (fun t => Slimit.op t f) '' Icc 0 u
  have hA : IsCompact A := isCompact_Icc.image (Slimit.stronglyContinuous f)
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨F, _, hF, hcover⟩ := hA.finite_cover_balls hthird
  have htail (g : C₀(E, ℝ)) :
      ∃ K : Set E, IsCompact K ∧ ∀ y ∉ K, dist (g y) 0 < ε / 3 :=
    mem_cocompact.mp (Metric.tendsto_nhds.mp (zero_at_infty g) (ε / 3) hthird)
  choose K hK hsmall using htail
  refine ⟨⋃ g ∈ F, K g, hF.isCompact_biUnion fun g _ => hK g, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hS f u) (ε / 3) hthird]
    with n hn t ht y hy
  have htu : t ∈ Icc 0 u := ⟨zero_le, ht⟩
  obtain ⟨g, hg, hball⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem _ htu))
  have hyK : y ∉ K g := fun h => hy (mem_iUnion₂.mpr ⟨g, hg, h⟩)
  have heval (a b : C₀(E, ℝ)) : dist (a y) (b y) ≤ dist a b :=
    BoundedContinuousFunction.dist_coe_le_dist (f := a.toBCF) (g := b.toBCF) y
  have h₁ : dist ((S n).op t f y) (Slimit.op t f y) < ε / 3 :=
    (heval _ _).trans_lt (by rw [dist_comm]; exact hn t htu)
  have h₂ : dist (Slimit.op t f y) (g y) < ε / 3 := (heval _ _).trans_lt hball
  have h₃ := hsmall g y hyK
  have h₄ := dist_triangle ((S n).op t f y) (Slimit.op t f y) (0 : ℝ)
  have h₅ := dist_triangle (Slimit.op t f y) (g y) (0 : ℝ)
  have hdist (a : ℝ) : dist a 0 = |a| := by rw [Real.dist_eq, sub_zero]
  rw [← hdist]
  linarith

variable [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
  [LocallyCompactSpace E]

private theorem exists_terminal_cutoff {T : ℝ} (S : C0FellerSemigroup E)
    (P : HasFellerPathLaw S (T := T)) (x : E) {η : ℝ} (hη : 0 < η) :
    ∃ g : C₀(E, ℝ), (∀ y, g y ∈ Icc (0 : ℝ) 1) ∧ 1 - η < S.op T.toNNReal g x := by
  let _ := completeMetrizable (F := E)
  let t : Icc (0 : ℝ) T := ⟨T, P.horizon_nonneg, le_rfl⟩
  let μ : ProbabilityMeasure E := (P.pathLaw x).map (fun p : D T E => p t)
  obtain ⟨K, hK, hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := (μ : Measure E)))
    (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
  obtain ⟨f, hfK, _, hfsupp, hfrange⟩ := exists_continuous_one_zero_of_isCompact
    hK isClosed_empty (disjoint_empty K)
  let fc : C_c(E, ℝ) := ⟨f, hfsupp⟩
  let g : C₀(E, ℝ) := fc
  refine ⟨g, hfrange, ?_⟩
  have hKreal : (μ : Measure E).real Kᶜ ≤ η / 2 :=
    ENNReal.toReal_le_of_le_ofReal (half_pos hη).le (hprob _ (mem_singleton _))
  rw [probReal_compl_eq_one_sub (s := K) hK.isClosed.measurableSet] at hKreal
  have hKint : (μ : Measure E).real K ≤ ∫ y, g y ∂(μ : Measure E) := by
    rw [← integral_indicator_one (s := K) hK.isClosed.measurableSet]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet)
      (BoundedContinuousFunction.integrable _ g.toBCF)
    intro y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      change 1 ≤ f y
      exact ge_of_eq (hfK hy)
    · rw [indicator_of_notMem hy]
      exact (hfrange y).1
  have hmap : (∫ y, g y ∂(μ : Measure E)) =
      ∫ p, g (p t) ∂(P.pathLaw x : Measure (D T E)) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (measurable_eval t).aemeasurable
      (f := fun y => g y) g.continuous.aestronglyMeasurable
  have hterminal : (∫ p, g (p t) ∂(P.pathLaw x : Measure (D T E))) =
      S.op T.toNNReal g x := by
    simpa [t, List.zip] using
      (fellerMarkovCompatible_iff_cylinders S P.pathLaw).mp P.markov x [t] [g] rfl (by simp)
  rw [hmap, hterminal] at hKint
  linarith

end BGW.Probability.Feller.PathLawConvergence
