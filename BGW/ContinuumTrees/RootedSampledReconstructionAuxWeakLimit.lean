/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weak limits of finite empirical measures

A Cauchy sequence of finitely supported laws is tight on a complete metric space.
-/

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal

public section

namespace BGW.MetricMeasure.RootedSampledReconstruction

private theorem finite_thickening_control {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (F : ℕ → Set X)
    (hF : ∀ n, (F n).Finite) (hμF : ∀ n, (μ n : Measure X) (F n)ᶜ = 0)
    (hμ : CauchySeq (fun n ↦ LevyProkhorov.ofMeasure (μ n)))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ' : δ ≠ ∞) :
    ∃ G : Set X, G.Finite ∧
      ∀ n, (μ n : Measure X) (⋃ x ∈ G, closedBall x δ.toReal)ᶜ ≤ δ := by
  classical
  have hr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ'
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hμ δ.toReal hr
  let G := ⋃ k ∈ (Finset.range (N + 1) : Set ℕ), F k
  let K := ⋃ x ∈ G, closedBall x δ.toReal
  have hG : G.Finite := (Finset.range (N + 1)).finite_toSet.biUnion (fun k _ ↦ hF k)
  have hc : IsClosed K := hG.isClosed_biUnion (fun _ _ ↦ isClosed_closedBall)
  have hsubset (k : ℕ) (hk : k ≤ N) : F k ⊆ G :=
    subset_biUnion_of_mem (by simpa only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      using hk)
  refine ⟨G, hG, fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · have hs : F k ⊆ K := fun x hx ↦
      mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hsubset k hk hx, mem_closedBall_self hr.le⟩⟩
    exact (measure_mono_null (compl_subset_compl.mpr hs) (hμF k)).le.trans zero_le
  · have hdist := hN k (le_of_not_ge hk) N le_rfl
    change levyProkhorovDist (μ k : Measure X) (μ N : Measure X) < δ.toReal at hdist
    have hdist' : levyProkhorovEDist (μ k : Measure X) (μ N : Measure X) < δ :=
      (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _) hδ').mp hdist
    have hpre : thickening δ.toReal Kᶜ ⊆ (F N)ᶜ := by
      intro x hx hxN
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
      exact hy (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hsubset N le_rfl hxN,
        mem_closedBall.mpr (by simpa only [dist_comm] using hxy.le)⟩⟩)
    have hnull := measure_mono_null hpre (hμF N)
    simpa only [hnull, zero_add] using
      left_measure_le_of_levyProkhorovEDist_lt hdist' hc.measurableSet.compl

private theorem tight_of_cauchy_finite {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (F : ℕ → Set X)
    (hF : ∀ n, (F n).Finite) (hμF : ∀ n, (μ n : Measure X) (F n)ᶜ = 0)
    (hμ : CauchySeq (fun n ↦ LevyProkhorov.ofMeasure (μ n))) :
    IsTightMeasureSet (range fun n ↦ (μ n : Measure X)) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨a, ha, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let δ (n : ℕ) : ℝ≥0∞ := min (a n) (ENNReal.ofReal (r n))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hδ (n : ℕ) : 0 < δ n := lt_min (ha n) (ENNReal.ofReal_pos.mpr (hr n))
  have hδ' (n : ℕ) : δ n ≠ ∞ :=
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hδr (n : ℕ) : (δ n).toReal ≤ r n := by
    rw [← ENNReal.toReal_ofReal (hr n).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
  choose G hG hmass using fun n ↦
    finite_thickening_control μ F hF hμF hμ (hδ n) (hδ' n)
  let K (n : ℕ) := ⋃ x ∈ G n, closedBall x (δ n).toReal
  have hc (n : ℕ) : IsClosed (K n) := (hG n).isClosed_biUnion
    (fun _ _ ↦ isClosed_closedBall)
  have hclosed : IsClosed (⋂ n, K n) := isClosed_iInter hc
  have htot : TotallyBounded (⋂ n, K n) := by
    apply Metric.totallyBounded_iff.mpr
    intro η hη
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    refine ⟨G n, hG n, fun x hx ↦ ?_⟩
    have hxn : x ∈ K n := mem_iInter.mp hx n
    obtain ⟨y, hy⟩ := mem_iUnion.mp hxn
    obtain ⟨hyG, hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyG,
      ((mem_closedBall.mp hxy).trans (hδr n)).trans_lt hn⟩⟩
  refine ⟨⋂ n, K n, isCompact_iff_totallyBounded_isComplete.mpr
    ⟨htot, hclosed.isComplete⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [compl_iInter]
  exact ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n ↦
    (hmass n k).trans (min_le_left _ _))).trans hsum.le

/-- Weak convergence of finitely supported probabilities is equivalent to being Cauchy in
the Lévy–Prokhorov metric on a complete separable space. -/
theorem exists_tendsto_iff_cauchySeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (F : ℕ → Set X)
    (hF : ∀ n, (F n).Finite) (hμF : ∀ n, (μ n : Measure X) (F n)ᶜ = 0) :
    (∃ ν, Tendsto μ atTop (𝓝 ν)) ↔
      CauchySeq (fun n ↦ LevyProkhorov.ofMeasure (μ n)) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  constructor
  · rintro ⟨ν, hν⟩
    exact (e.continuous.tendsto ν |>.comp hν).cauchySeq
  · intro h
    let S := range μ
    have ht := tight_of_cauchy_finite μ F hF hμF h
    have hS : IsCompact (closure S) := by
      apply isCompact_closure_of_isTightMeasureSet
      convert ht using 1
      ext m
      exact ⟨fun ⟨_, ⟨n, rfl⟩, hm⟩ ↦ ⟨n, hm⟩,
        fun ⟨n, hm⟩ ↦ ⟨μ n, mem_range_self n, hm⟩⟩
    obtain ⟨ν, -, φ, hφ, hlim⟩ := hS.tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
    have hlim' := tendsto_nhds_of_cauchySeq_of_subseq h hφ.tendsto_atTop
      (e.continuous.tendsto ν |>.comp hlim)
    exact ⟨ν, e.symm.continuous.tendsto (e ν) |>.comp hlim'⟩

end BGW.MetricMeasure.RootedSampledReconstruction
