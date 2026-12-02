/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic

import all BGW.Probability.Feller.PathLawConvergenceAuxProperMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-!
# Weak convergence from product `C₀` tests

Product coordinate tests determine probabilities on a finite product of locally compact separable
metric spaces. Cutoffs give tightness; the generated algebra separates points.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty BigOperators
  BoundedContinuousFunction CompactlySupported

namespace BGW.Probability.Feller.PathLawConvergence

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E]
  {ι : Type*} [Fintype ι]

private noncomputable def liftTest (t : ι) (f : C₀(E, ℝ)) : (ι → E) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => f (z t))
    (f.continuous.comp (continuous_apply t)) ‖f‖ (fun z => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact f.toBCF.norm_coe_le_norm (z t))

private noncomputable def compactTest (f : C_c(E, ℝ)) : C₀(E, ℝ) := f

omit [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
  [LocallyCompactSpace E] in
private theorem compactTest_apply (f : C_c(E, ℝ)) (x : E) : compactTest f x = f x := rfl

omit [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E] in
private theorem compactTest_integrable (μ : Measure E) [IsFiniteMeasure μ] (f : C_c(E, ℝ)) :
    Integrable (fun x => compactTest f x) μ :=
  BoundedContinuousFunction.integrable μ (compactTest f).toBCF

omit [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E] in
private theorem tail_le_one_sub_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (f : C_c(E, ℝ)) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    μ.real (tsupport (f : E → ℝ))ᶜ ≤ 1 - ∫ x, compactTest f x ∂μ := by
  have hi : Integrable (compactTest f) μ := compactTest_integrable μ f
  have hind : Integrable ((tsupport (f : E → ℝ))ᶜ.indicator (1 : E → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (isClosed_tsupport (f : E → ℝ)).measurableSet.compl
  have hone : Integrable (fun x => 1 - compactTest f x) μ :=
    (integrable_const (1 : ℝ)).sub hi
  have hle : (tsupport (f : E → ℝ))ᶜ.indicator (1 : E → ℝ) ≤
      fun x => 1 - compactTest f x := by
    intro x
    by_cases hx : x ∈ tsupport (f : E → ℝ)
    · rw [Set.indicator_of_notMem (show x ∉ (tsupport (f : E → ℝ))ᶜ from fun h => h hx)]
      exact sub_nonneg.mpr (compactTest_apply f x ▸ (hf x).2)
    · rw [Set.indicator_of_mem hx]
      simp only [Pi.one_apply, compactTest_apply]
      rw [image_eq_zero_of_notMem_tsupport hx]
      norm_num
  rw [← integral_indicator_one (isClosed_tsupport (f : E → ℝ)).measurableSet.compl]
  calc
    _ ≤ ∫ x, (1 - compactTest f x) ∂μ := integral_mono hind hone hle
    _ = _ := by rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]

private theorem cutoff_tail (R : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hcyl : ∀ f : C₀(E, ℝ), Tendsto (fun n => ∫ x, f x ∂(R n)) atTop
      (𝓝 (∫ x, f x ∂(Q : Measure E)))) {η : ℝ} (hη : 0 < η) :
    ∃ L : Set E, IsCompact L ∧ ∃ N, ∀ n ≥ N,
      (R n : Measure E) Lᶜ ≤ ENNReal.ofReal η := by
  let _ := completeMetrizable (F := E)
  obtain ⟨K, hK, hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := (Q : Measure E)))
    (ENNReal.ofReal (η / 3)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hQK := hprob (Q : Measure E) (mem_singleton _)
  obtain ⟨f, hfK, hf0, hfsupp, hfrange⟩ := exists_continuous_one_zero_of_isCompact
    hK isClosed_empty (disjoint_empty K)
  let fc : C_c(E, ℝ) := ⟨f, hfsupp⟩
  let g : C₀(E, ℝ) := compactTest fc
  have hQreal : (Q : Measure E).real Kᶜ ≤ η / 3 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using hQK)
  have hQKreal : 1 - η / 3 ≤ (Q : Measure E).real K := by
    rw [probReal_compl_eq_one_sub (s := K) hK.isClosed.measurableSet] at hQreal
    linarith
  have hQint : 1 - η / 3 ≤ ∫ x, g x ∂(Q : Measure E) := by
    apply hQKreal.trans
    rw [← integral_indicator_one (s := K) hK.isClosed.measurableSet]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet)
      (compactTest_integrable _ fc)
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      change 1 ≤ f x
      simpa only [hfK hx, Pi.one_apply] using (le_refl (1 : ℝ))
    · rw [Set.indicator_of_notMem hx]
      exact (hfrange x).1
  have hintegral : ∀ᶠ n in atTop, 1 - 2 * η / 3 < ∫ x, g x ∂(R n) :=
    (hcyl g).eventually (Ioi_mem_nhds (show 1 - 2 * η / 3 < ∫ x, g x ∂(Q : Measure E) by
      have hthird : 0 < η / 3 := by positivity
      linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hintegral
  refine ⟨tsupport (fc : E → ℝ), hfsupp, N, fun n hn => ?_⟩
  have htail := tail_le_one_sub_integral (R n) fc hfrange
  change (R n : Measure E).real (tsupport (fc : E → ℝ))ᶜ ≤
    1 - ∫ x, g x ∂(R n) at htail
  have hreal : (R n : Measure E).real (tsupport (fc : E → ℝ))ᶜ ≤ η := by
    have hnint := hN n hn
    change 1 - 2 * η / 3 < ∫ x, g x ∂(R n) at hnint
    linarith
  exact (ENNReal.le_ofReal_iff_toReal_le (a := (R n : Measure E) (tsupport (fc : E → ℝ))ᶜ)
    (b := η) (measure_ne_top _ _) hη.le).mpr hreal

private theorem tight_finite_prefix (R : ℕ → ProbabilityMeasure (ι → E)) (N : ℕ) :
    IsTightMeasureSet ((fun n => (R n : Measure (ι → E))) '' {n | n < N}) := by
  let _ := completeMetrizable (F := E)
  induction N with
  | zero =>
      apply (isTightMeasureSet_singleton (μ := (0 : Measure (ι → E)))).subset
      simp
  | succ N ih =>
      apply (ih.union (isTightMeasureSet_singleton (μ := (R N : Measure (ι → E))))).subset
      rintro μ ⟨n, hn, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · exact Or.inl ⟨n, hn, rfl⟩
      · exact Or.inr rfl

private theorem finiteProduct_tight (R : ℕ → ProbabilityMeasure (ι → E))
    (Q : ProbabilityMeasure (ι → E))
    (hcyl : ∀ (t : ι) (f : C₀(E, ℝ)),
      Tendsto (fun n => ∫ z : ι → E, f (z t) ∂(R n)) atTop
        (𝓝 (∫ z : ι → E, f (z t) ∂(Q : Measure (ι → E))))) :
    IsTightMeasureSet (Set.range fun n => (R n : Measure (ι → E))) := by
  classical
  let _ := completeMetrizable (F := E)
  cases isEmpty_or_nonempty ι with
  | inl hemp =>
      let _ := hemp
      refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr (fun η hη => ?_)
      exact ⟨univ, isCompact_univ, by simp⟩
  | inr hnonempty =>
      let _ := hnonempty
      refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr (fun η hη => ?_)
      by_cases hηtop : η = ∞
      · subst η
        exact ⟨∅, isCompact_empty, by simp⟩
      let r := η.toReal
      have hr : 0 < r := ENNReal.toReal_pos hη.ne' hηtop
      let ν : ι → ℕ → ProbabilityMeasure E := fun t n => (R n).map (fun z => z t)
      have hcyl' (t : ι) (f : C₀(E, ℝ)) : Tendsto (fun n => ∫ x, f x ∂(ν t n)) atTop
          (𝓝 (∫ x, f x ∂((Q.map (fun z => z t)) : Measure E))) := by
        have hmap (μ : ProbabilityMeasure (ι → E)) :
            (∫ x, f x ∂((μ.map (fun z => z t)) : Measure E)) =
              ∫ z : ι → E, f (z t) ∂(μ : Measure (ι → E)) := by
          rw [ProbabilityMeasure.toMeasure_map,
            integral_map (measurable_pi_apply t).aemeasurable
              f.continuous.aestronglyMeasurable]
        simpa only [ν, hmap] using hcyl t f
      have hbound' (t : ι) : ∃ K : Set E, IsCompact K ∧ ∃ N, ∀ n ≥ N,
          (R n : Measure (ι → E)) {z | z t ∉ K} ≤
            ENNReal.ofReal (r / (2 * Fintype.card ι : ℝ)) := by
        obtain ⟨K, hK, N, hN⟩ := cutoff_tail (ν t) (Q.map (fun z => z t)) (hcyl' t)
          (show 0 < r / (2 * Fintype.card ι : ℝ) by positivity)
        refine ⟨K, hK, N, fun n hn => ?_⟩
        calc
          (R n : Measure (ι → E)) {z | z t ∉ K} = (ν t n : Measure E) Kᶜ := by
            rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply]
            · rfl
            · exact measurable_pi_apply t
            · exact hK.isClosed.measurableSet.compl
          _ ≤ _ := hN n hn
      choose K hK N hN using hbound'
      let M := Finset.univ.sup N
      have hprefix : IsTightMeasureSet ((fun n => (R n : Measure (ι → E))) ''
          {n | n < M}) := tight_finite_prefix R M
      obtain ⟨C, hC, hCprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        hprefix (ENNReal.ofReal (r / 2)) (ENNReal.ofReal_pos.mpr (half_pos hr))
      refine ⟨C ∪ Set.pi univ K, hC.union (isCompact_univ_pi hK), ?_⟩
      rintro μ ⟨n, rfl⟩
      by_cases hn : n < M
      · apply le_trans (measure_mono ?_) ((hCprob _ ⟨n, hn, rfl⟩).trans ?_)
        · exact compl_subset_compl.mpr subset_union_left
        · exact (ENNReal.ofReal_le_ofReal (half_le_self hr.le)).trans
            (ENNReal.ofReal_toReal hηtop).le
      · have hMn (t : ι) : N t ≤ M := Finset.le_sup (f := N) (Finset.mem_univ t)
        calc
          (R n : Measure (ι → E)) (C ∪ Set.pi univ K)ᶜ ≤
              (R n : Measure (ι → E)) (Set.pi univ K)ᶜ :=
            measure_mono (compl_subset_compl.mpr subset_union_right)
          _ ≤ ∑' t, (R n : Measure (ι → E)) {z | z t ∉ K t} := by
            apply le_trans (measure_mono ?_) (measure_iUnion_le _)
            intro z hz
            simpa only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
              Set.mem_iUnion, Set.mem_ofPred_eq, not_forall] using hz
          _ ≤ ∑' _t : ι, ENNReal.ofReal (r / (2 * Fintype.card ι : ℝ)) := by
            apply ENNReal.tsum_le_tsum
            intro t
            exact hN t n ((hMn t).trans (Nat.le_of_not_lt hn))
          _ = ENNReal.ofReal (r / 2) := by
            rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg]
            · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
              congr 1
              field_simp
            · intro t ht
              positivity
          _ ≤ η := (ENNReal.ofReal_le_ofReal (half_le_self hr.le)).trans
            (ENNReal.ofReal_toReal hηtop).le

private noncomputable def testAlgebra : StarSubalgebra ℝ ((ι → E) →ᵇ ℝ) :=
  StarAlgebra.adjoin ℝ (Set.range fun q : ι × C₀(E, ℝ) => liftTest q.1 q.2)

omit [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
  [LocallyCompactSpace E] [Fintype ι] in
private theorem star_bcf_id (g : (ι → E) →ᵇ ℝ) : star g = g := by
  ext z
  simp

private noncomputable def cylinderTest (l : List (ι × C₀(E, ℝ))) : (ι → E) →ᵇ ℝ :=
  (l.map fun q => liftTest q.1 q.2).prod

omit [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
  [LocallyCompactSpace E] [Fintype ι] in
private theorem cylinderTest_apply (l : List (ι × C₀(E, ℝ))) (z : ι → E) :
    cylinderTest l z = (l.map fun q => q.2 (z q.1)).prod := by
  induction l with
  | nil => simp [cylinderTest]
  | cons q l ih =>
      change (liftTest q.1 q.2 * cylinderTest l) z =
        q.2 (z q.1) * (l.map fun q => q.2 (z q.1)).prod
      rw [BoundedContinuousFunction.mul_apply, ih]
      rfl

omit [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
  [LocallyCompactSpace E] [Fintype ι] in
private theorem monomial_eq_cylinder (g : (ι → E) →ᵇ ℝ)
    (hg : g ∈ Submonoid.closure (Set.range (fun q : ι × C₀(E, ℝ) => liftTest q.1 q.2) ∪
      star (Set.range (fun q : ι × C₀(E, ℝ) => liftTest q.1 q.2)))) :
    ∃ l, g = cylinderTest l := by
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
      rcases hg with hg | hg
      · obtain ⟨q, rfl⟩ := hg
        exact ⟨[q], by simp [cylinderTest]⟩
      · obtain ⟨q, hq⟩ := hg
        have hqg : liftTest q.1 q.2 = g := by simpa only [star_bcf_id] using hq
        exact ⟨[q], by simpa [cylinderTest] using hqg.symm⟩
  | one => exact ⟨[], by simp [cylinderTest]⟩
  | mul g h _ _ hg hh =>
      obtain ⟨l, rfl⟩ := hg
      obtain ⟨m, rfl⟩ := hh
      refine ⟨l ++ m, ?_⟩
      change cylinderTest l * cylinderTest m = cylinderTest (l ++ m)
      simp [cylinderTest, List.map_append, List.prod_append]

omit [LocallyCompactSpace E] in
private theorem tendsto_integral_testAlgebra (R : ℕ → ProbabilityMeasure (ι → E))
    (Q : ProbabilityMeasure (ι → E))
    (hproduct : ∀ l : List (ι × C₀(E, ℝ)),
      Tendsto (fun n => ∫ z : ι → E, (cylinderTest l) z ∂(R n)) atTop
        (𝓝 (∫ z : ι → E, (cylinderTest l) z ∂(Q : Measure (ι → E)))))
    (g : (ι → E) →ᵇ ℝ) (hg : g ∈ testAlgebra) :
    Tendsto (fun n => ∫ z : ι → E, g z ∂(R n)) atTop
      (𝓝 (∫ z : ι → E, g z ∂(Q : Measure (ι → E)))) := by
  have hgs : g ∈ Submodule.span ℝ (Submonoid.closure
      (Set.range (fun q : ι × C₀(E, ℝ) => liftTest q.1 q.2) ∪
        star (Set.range (fun q : ι × C₀(E, ℝ) => liftTest q.1 q.2)))) := by
    change g ∈ testAlgebra.toSubalgebra.toSubmodule at hg
    rw [testAlgebra, StarAlgebra.adjoin_eq_span] at hg
    exact hg
  clear hg
  induction hgs using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨l, rfl⟩ := monomial_eq_cylinder g hg
      exact hproduct l
  | zero => simp
  | add g h _ _ hg hh =>
      simp_rw [BoundedContinuousFunction.add_apply]
      simp_rw [integral_add (BoundedContinuousFunction.integrable _ _)
        (BoundedContinuousFunction.integrable _ _)]
      exact hg.add hh
  | smul r g _ hg =>
      simp_rw [BoundedContinuousFunction.smul_apply, integral_smul]
      exact hg.const_smul r

omit [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E] [Fintype ι] in
private theorem testAlgebra_separatesPoints :
    Set.SeparatesPoints ((fun f : C(ι → E, ℝ) => (f : (ι → E) → ℝ)) ''
      (↑((testAlgebra (E := E) (ι := ι)).map
        (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)) : Set C(ι → E, ℝ))) := by
  intro x y hxy
  obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨f, hf1, hf0, hfsupp, hfrange⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x t)) (isClosed_singleton (x := y t))
    (by simpa using ht)
  let fc : C_c(E, ℝ) := ⟨f, hfsupp⟩
  let g : C₀(E, ℝ) := compactTest fc
  let b : (ι → E) →ᵇ ℝ := liftTest t g
  let c : C(ι → E, ℝ) := BoundedContinuousFunction.toContinuousMapStarₐ ℝ b
  have hc : c ∈ (testAlgebra (E := E) (ι := ι)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℝ) := by
    apply StarSubalgebra.mem_map.mpr
    exact ⟨b, StarAlgebra.subset_adjoin ℝ _ ⟨(t, g), rfl⟩, rfl⟩
  refine ⟨c, ⟨⟨c, hc, rfl⟩, ?_⟩⟩
  change f (x t) ≠ f (y t)
  rw [hf1 (mem_singleton _), hf0 (mem_singleton _)]
  norm_num

/-- Product `C₀` tests determine convergence of probability measures on finite products. -/
private theorem tendsto_probabilityMeasure_pi_of_cylinders (R : ℕ → ProbabilityMeasure (ι → E))
    (Q : ProbabilityMeasure (ι → E))
    (hcyl : ∀ (t : ι) (f : C₀(E, ℝ)),
      Tendsto (fun n => ∫ z : ι → E, f (z t) ∂(R n)) atTop
        (𝓝 (∫ z : ι → E, f (z t) ∂(Q : Measure (ι → E)))))
    (hproduct : ∀ l : List (ι × C₀(E, ℝ)),
      Tendsto (fun n => ∫ z : ι → E, (cylinderTest l) z ∂(R n)) atTop
        (𝓝 (∫ z : ι → E, (cylinderTest l) z ∂(Q : Measure (ι → E))))) :
    Tendsto R atTop (𝓝 Q) := by
  let _ := completeMetrizable (F := E)
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (finiteProduct_tight R Q hcyl) testAlgebra_separatesPoints
  intro g hg
  exact tendsto_integral_testAlgebra R Q hproduct g hg

end BGW.Probability.Feller.PathLawConvergence
