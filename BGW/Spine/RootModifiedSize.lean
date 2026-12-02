/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.RootModified
public import BGW.Spine.SizeBias
public import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Attraction.SizeProbability
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Size asymptotics of root-modified BGW trees

Under an aperiodic stable-domain hypothesis and a positive finite root mean, normalized size masses,
conditioned root degrees, and largest-child complements have their stable limits. Root-degree
convergence is uniform over all degrees. The joint limit identifies the size-biased root law times
the remaining-forest weight, including at null root atoms. This is Proposition 2.6 in
[KortchemskiMarzouk2015].
-/

@[expose] public section

namespace BGW.LocallyFinite

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.StableTrees BGW.StableTrees.Attraction
open scoped ENNReal BigOperators Topology

private noncomputable def weightedRootAtom (μ₀ : Measure ℕ) (L : ℕ) : ℝ :=
  ((L : ℝ≥0∞) * μ₀ {L}).toReal

private noncomputable def localWalkTerm (μ : PMF ℕ) (B : ℕ → ℝ) (q L : ℕ) : ℝ :=
  B q * walkProb μ q (-(L : ℤ))

private theorem weightedRootAtom_summable {μ₀ : Measure ℕ}
    (hmfin : offspringMean μ₀ ≠ ⊤) : Summable (weightedRootAtom μ₀) := by
  apply ENNReal.summable_toReal
  simpa only [offspringMean, lintegral_countable'] using hmfin

private theorem tsum_weightedRootAtom {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] :
    (∑' L, weightedRootAtom μ₀ L) = (offspringMean μ₀).toReal := by
  unfold weightedRootAtom
  have h : ∀ L : ℕ, (L : ℝ≥0∞) * μ₀ {L} ≠ ⊤ := fun L =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) (measure_ne_top _ _)
  rw [← ENNReal.tsum_toReal_eq h]
  simp only [offspringMean, lintegral_countable']

private theorem tendsto_localWalkTerm {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ) (L : ℕ) :
    Tendsto (localWalkTerm μ B · L) atTop (𝓝 (Scalar.stableDensity α 0)) := by
  have hd := (Attraction.aperiodic_iff_latticeSpan_eq_one h.critical h.nondegenerate).mp hap
  have harg : Tendsto (fun q : ℕ => (-(L : ℤ) : ℝ) / B q) atTop (𝓝 0) :=
    (Scalar.tendsto_atTop h).const_div_atTop _
  have hden : Tendsto (fun q : ℕ => Scalar.stableDensity α ((-(L : ℤ) : ℝ) / B q))
      atTop (𝓝 (Scalar.stableDensity α 0)) :=
    (Scalar.continuous_stableDensity h.alpha_mem).continuousAt.tendsto.comp harg
  have hlocal : Tendsto (fun q : ℕ => localWalkTerm μ B q L -
      Scalar.stableDensity α ((-(L : ℤ) : ℝ) / B q)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Scalar.localLimit_aperiodic h hd (half_pos hε)
    refine ⟨N, fun q hq => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (by simpa [localWalkTerm] using hN q hq (-(L : ℤ))) (half_lt_self hε)
  have hlim := hlocal.add hden
  rw [zero_add] at hlim
  exact hlim.congr' (Eventually.of_forall fun q => by simp [localWalkTerm])

private theorem tendsto_normalizedForest {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ) (L : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q * (forestWeight μ L q).toReal) atTop
      (𝓝 ((L : ℝ) * Scalar.stableDensity α 0)) := by
  by_cases hL : L = 0
  · subst L
    have hz : (fun q : ℕ => (q : ℝ) * B q * (forestWeight μ 0 q).toReal) =ᶠ[atTop]
        fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with q hq
      rw [Scalar.forestWeight_zero_left, ite_eq_right (by omega)]
      simp
    have ht := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hz.symm
    simpa using ht
  · have hL1 : 1 ≤ L := by omega
    have hlim := (tendsto_localWalkTerm h hap L).const_mul (L : ℝ)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hkem := Scalar.natCast_mul_forestWeight_toReal μ hL1 q
    rw [localWalkTerm]
    symm
    calc
      (q : ℝ) * B q * (forestWeight μ L q).toReal =
          B q * ((q : ℝ) * (forestWeight μ L q).toReal) := by ring
      _ = B q * ((L : ℝ) * walkProb μ q (-(L : ℤ))) := by rw [hkem]
      _ = (L : ℝ) * (B q * walkProb μ q (-(L : ℤ))) := by ring

private theorem modifiedSizeNorm_eq_tsum {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    (μ : PMF ℕ) (B : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) (hBq : 0 < B q) :
    ((q + 1 : ℕ) : ℝ) * B (q + 1) *
        (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal =
      ∑' L : ℕ, weightedRootAtom μ₀ L * (((q + 1 : ℕ) : ℝ) / q *
        (B (q + 1) / B q) * localWalkTerm μ B q L) := by
  have htop : ∀ L : ℕ, μ₀ {L} * forestWeight (fun d => μ.toMeasure {d}) L q ≠ ⊤ := by
    intro L
    apply ENNReal.mul_ne_top (measure_ne_top _ _)
    rw [← forestLaw_forestSizeEvent μ.toMeasure]
    exact measure_ne_top _ _
  rw [rootModifiedLaw_sizeEvent_succ, ENNReal.tsum_toReal_eq htop, ← tsum_mul_left]
  apply tsum_congr
  intro L
  by_cases hL : L = 0
  · subst L
    have hw0 : weightedRootAtom μ₀ 0 = 0 := by simp [weightedRootAtom]
    rw [hw0]
    simp [Scalar.forestWeight_zero_left, show q ≠ 0 by omega]
  · have hL1 : 1 ≤ L := by omega
    have hkem : (q : ℝ) * (forestWeight (fun d => μ.toMeasure {d}) L q).toReal =
        (L : ℝ) * walkProb μ q (-(L : ℤ)) := by
      simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
        Scalar.natCast_mul_forestWeight_toReal μ hL1 q
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hB0 : B q ≠ 0 := hBq.ne'
    unfold weightedRootAtom localWalkTerm
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    field_simp
    linear_combination B (q + 1) * (μ₀ {L}).toReal * hkem

/-- Under the aperiodic stable regime and positive finite root mean, the normalized modified-tree
size mass converges to the root mean times the stable density at zero. -/
theorem tendsto_rootModified_sizeNorm {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (hap : Attraction.Aperiodic μ) (hm0 : offspringMean μ₀ ≠ 0)
    (hmfin : offspringMean μ₀ ≠ ⊤) :
    Tendsto (fun n : ℕ => (n : ℝ) * B n *
      (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n)).toReal) atTop
      (𝓝 ((offspringMean μ₀).toReal * Scalar.stableDensity α 0)) := by
  have hmean : 0 < (offspringMean μ₀).toReal := ENNReal.toReal_pos hm0 hmfin
  let w : ℕ → ℝ := weightedRootAtom μ₀
  let R : ℕ → ℕ → ℝ := fun q L => localWalkTerm μ B q L
  let f : ℕ → ℕ → ℝ := fun q L => w L * (((q + 1 : ℕ) : ℝ) / q *
    (B (q + 1) / B q) * R q L)
  have hw : Summable w := weightedRootAtom_summable hmfin
  have hqRatio : Tendsto (fun q : ℕ => ((q + 1 : ℕ) : ℝ) / q) atTop (𝓝 1) := by
    have h0 : Tendsto (fun q : ℕ => (1 : ℝ) + 1 / q) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply h0.congr'
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    push_cast
    field_simp
  have hpoint : ∀ L : ℕ, Tendsto (f · L) atTop (𝓝 (w L * Scalar.stableDensity α 0)) := by
    intro L
    have hlim := ((hqRatio.mul (Scalar.tendsto_succ_div h)).mul
      (tendsto_localWalkTerm h hap L)).const_mul (w L)
    simpa [f, R] using hlim
  obtain ⟨C, hC⟩ := Scalar.exists_walkProb_le h
  let D : ℝ := max C (1 + (offspringMean μ₀).toReal)
  have hD : 0 < D := by positivity
  have hbound : ∃ K : ℝ, Summable (fun L => K * w L) ∧ ∀ᶠ q : ℕ in atTop, ∀ L : ℕ,
      ‖f q L‖ ≤ K * w L := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (Scalar.tendsto_succ_div h) 2 (by norm_num)
    refine ⟨6 * D, hw.mul_left _, ?_⟩
    filter_upwards [eventually_ge_atTop (max N 1)] with q hq L
    have hq1 : 1 ≤ q := (le_max_right _ _).trans hq
    have hqN : N ≤ q := (le_max_left _ _).trans hq
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    have hBq : 0 < B q := h.pos q hq1
    have hBnext : 0 < B (q + 1) := h.pos (q + 1) (by omega)
    have hR0 : 0 ≤ R q L := by
      exact mul_nonneg hBq.le (Scalar.walkProb_nonneg μ _ _)
    have hR : R q L ≤ D := by
      calc
        R q L ≤ B q * (D / B q) := by
          apply mul_le_mul_of_nonneg_left _ hBq.le
          exact (hC q hq1 (-(L : ℤ))).trans (by
            gcongr; exact le_max_left C (1 + (offspringMean μ₀).toReal))
        _ = D := by field_simp
    have hBr : 0 ≤ B (q + 1) / B q := div_nonneg hBnext.le hBq.le
    have hBr3 : B (q + 1) / B q < 3 := by
      have hdist := hN q hqN
      rw [Real.dist_eq] at hdist
      have hh := (abs_lt.1 hdist).2
      linarith
    have hqr0 : 0 ≤ ((q + 1 : ℕ) : ℝ) / q := by positivity
    have hqr2 : ((q + 1 : ℕ) : ℝ) / q ≤ 2 := by
      rw [div_le_iff₀ hqR]
      exact_mod_cast (show q + 1 ≤ 2 * q by omega)
    have hw0 : 0 ≤ w L := ENNReal.toReal_nonneg
    have hf0 : 0 ≤ f q L := by
      exact mul_nonneg hw0 (mul_nonneg (mul_nonneg hqr0 hBr) hR0)
    rw [Real.norm_eq_abs, abs_of_nonneg hf0]
    have hfactor : ((q + 1 : ℕ) : ℝ) / q * (B (q + 1) / B q) * R q L ≤
        2 * (3 * D) := by
      have h1 : ((q + 1 : ℕ) : ℝ) / q * (B (q + 1) / B q) ≤ 2 * 3 :=
        mul_le_mul hqr2 hBr3.le hBr (by norm_num)
      calc
        _ ≤ (2 * 3) * D := mul_le_mul h1 hR hR0 (by positivity)
        _ = 2 * (3 * D) := by ring
    calc
      f q L ≤ w L * (2 * (3 * D)) := mul_le_mul_of_nonneg_left hfactor hw0
      _ = 6 * D * w L := by ring
  obtain ⟨K, hKw, hev⟩ := hbound
  have hsum : Tendsto (fun q => ∑' L, f q L) atTop
      (𝓝 (∑' L, w L * Scalar.stableDensity α 0)) := by
    apply tendsto_tsum_of_dominated_convergence hKw hpoint
    filter_upwards [hev] with q hq L
    exact hq L
  have hid : (fun q => ∑' L, f q L) =ᶠ[atTop] fun q : ℕ =>
      ((q + 1 : ℕ) : ℝ) * B (q + 1) *
        (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    exact (modifiedSizeNorm_eq_tsum μ B hq (h.pos q hq)).symm
  have hlim := hsum.congr' hid
  have hLimEq : (∑' L, w L * Scalar.stableDensity α 0) =
      (offspringMean μ₀).toReal * Scalar.stableDensity α 0 := by
    rw [tsum_mul_right]
    exact congrArg (· * Scalar.stableDensity α 0) tsum_weightedRootAtom
  rw [hLimEq] at hlim
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

/-- Every sufficiently large size is admissible for the root-modified law under
the aperiodic stable regime and a nonzero root mean. -/
theorem rootModifiedLaw_sizeEvent_ne_zero_eventually {μ₀ : Measure ℕ}
    [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ)
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0 := by
  have hmean : 0 < (offspringMean μ₀).toReal := ENNReal.toReal_pos hm0 hmfin
  have hpos : 0 < (offspringMean μ₀).toReal * Scalar.stableDensity α 0 :=
    mul_pos hmean (Scalar.stableDensity_zero_pos h.alpha_mem)
  have hev := (tendsto_rootModified_sizeNorm μ h hap hm0 hmfin).eventually
    (lt_mem_nhds hpos)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  intro hz
  rw [hz] at hn
  simp only [ENNReal.toReal_zero, mul_zero] at hn
  exact (lt_irrefl 0 hn)

private theorem rootDegreeCond_apply (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (q L : ℕ) :
    rootModifiedCondSize μ₀ μ (q + 1) {T | degree T = L} =
      (μ₀ {L} * forestWeight (fun d => μ {d}) L q) /
        rootModifiedLaw μ₀ μ (sizeEvent (q + 1)) := by
  rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent (q + 1)),
    rootModifiedLaw_size_inter_degree, ENNReal.div_eq_inv_mul]

private theorem sizeBiased_toReal {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤) (L : ℕ) :
    (Spine.sizeBiased μ₀ hm0 hmfin L).toReal =
      weightedRootAtom μ₀ L / (offspringMean μ₀).toReal := by
  rw [Spine.sizeBiased_apply, ENNReal.toReal_div, weightedRootAtom]

/-- For each fixed degree, the size-conditioned root law converges to the
size-biased root offspring law, including at null root atoms. -/
theorem tendsto_rootModified_rootDegree {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (hap : Attraction.Aperiodic μ) (hm0 : offspringMean μ₀ ≠ 0)
    (hmfin : offspringMean μ₀ ≠ ⊤) (L : ℕ) :
    Tendsto (fun n : ℕ => rootModifiedCondSize μ₀ μ.toMeasure n {T | degree T = L})
      atTop (𝓝 (Spine.sizeBiased μ₀ hm0 hmfin L)) := by
  have htop : ∀ n : ℕ,
      rootModifiedCondSize μ₀ μ.toMeasure n {T | degree T = L} ≠ ⊤ := by
    intro n
    by_cases hz : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) = 0
    · rw [rootModifiedCondSize_eq_zero μ₀ μ.toMeasure hz]
      simp
    · rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent n),
        ← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_ne_top (measure_ne_top _ _) hz
  apply (ENNReal.tendsto_toReal_iff htop ((Spine.sizeBiased μ₀ hm0 hmfin).apply_ne_top L)).mp
  have hden := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_rootModified_sizeNorm μ h hap hm0 hmfin)
  have hmean : 0 < (offspringMean μ₀).toReal := ENNReal.toReal_pos hm0 hmfin
  have hdens : 0 < Scalar.stableDensity α 0 := Scalar.stableDensity_zero_pos h.alpha_mem
  have hdenpos : (offspringMean μ₀).toReal * Scalar.stableDensity α 0 ≠ 0 :=
    (mul_pos hmean hdens).ne'
  have hnum : Tendsto (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * B (q + 1) *
      (μ₀ {L} * forestWeight (fun d => μ.toMeasure {d}) L q).toReal) atTop
      (𝓝 ((μ₀ {L}).toReal * ((L : ℝ) * Scalar.stableDensity α 0))) := by
    by_cases hL : L = 0
    · subst L
      simp only [Nat.cast_zero, zero_mul]
      have hz : (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * B (q + 1) *
          (μ₀ {0} * forestWeight (fun d => μ.toMeasure {d}) 0 q).toReal) =ᶠ[atTop]
          fun _ => (0 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with q hq
        rw [Scalar.forestWeight_zero_left, ite_eq_right (by omega)]
        simp
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
        hz.symm
    · have hL1 : 1 ≤ L := by omega
      have hqr : Tendsto (fun q : ℕ => ((q + 1 : ℕ) : ℝ) / q) atTop (𝓝 1) := by
        have h0 : Tendsto (fun q : ℕ => (1 : ℝ) + 1 / q) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        apply h0.congr'
        filter_upwards [eventually_ge_atTop 1] with q hq
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        push_cast
        field_simp
      have hbase := ((hqr.mul (Scalar.tendsto_succ_div h)).mul
        (tendsto_normalizedForest h hap L)).const_mul ((μ₀ {L}).toReal)
      simp only [one_mul] at hbase
      apply hbase.congr'
      filter_upwards [eventually_ge_atTop 1] with q hq
      have hkem : (q : ℝ) * (forestWeight (fun d => μ.toMeasure {d}) L q).toReal =
          (L : ℝ) * walkProb μ q (-(L : ℤ)) := by
        simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
          Scalar.natCast_mul_forestWeight_toReal μ hL1 q
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hB0 : B q ≠ 0 := (h.pos q hq).ne'
      simp only [ENNReal.toReal_mul,
        PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
      field_simp
  have hratio := hnum.div hden hdenpos
  have hlim : ((μ₀ {L}).toReal * ((L : ℝ) * Scalar.stableDensity α 0)) /
      ((offspringMean μ₀).toReal * Scalar.stableDensity α 0) =
      (Spine.sizeBiased μ₀ hm0 hmfin L).toReal := by
    rw [sizeBiased_toReal, weightedRootAtom, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    field_simp [hdenpos, (Scalar.stableDensity_zero_pos h.alpha_mem).ne']
  rw [hlim] at hratio
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hratio.congr'
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (rootModifiedLaw_sizeEvent_ne_zero_eventually μ h hap hm0 hmfin),
    eventually_ge_atTop 1] with q hqZ hq
  rw [rootDegreeCond_apply, ENNReal.toReal_div, ENNReal.toReal_mul]
  have hBnext : B (q + 1) ≠ 0 := (h.pos (q + 1) (by omega)).ne'
  have hnreal : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1)) ≠ 0 := hqZ
  have hnorm : B (q + 1) * (rootModifiedLaw μ₀ μ.toMeasure
      (sizeEvent (q + 1))).toReal ≠ 0 := by
    exact mul_ne_zero hBnext (ENNReal.toReal_pos hnreal (measure_ne_top _ _)).ne'
  change (((q + 1 : ℕ) : ℝ) * B (q + 1) *
      (μ₀ {L} * forestWeight (fun d => μ.toMeasure {d}) L q).toReal) /
      (((q + 1 : ℕ) : ℝ) * B (q + 1) *
        (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal) = _
  field_simp [hnorm, show ((q + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  rw [ENNReal.toReal_mul]

private theorem tendsto_complementNumerator {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ) {L : ℕ} (m : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q *
      ((L : ℝ≥0∞) * forestWeight μ 1 (q - m) * forestWeight μ (L - 1) m).toReal) atTop
      (𝓝 ((L : ℝ) * Scalar.stableDensity α 0 * (forestWeight μ (L - 1) m).toReal)) := by
  have hratio : Tendsto (fun q : ℕ => ((q - m : ℕ) : ℝ) / q) atTop (𝓝 1) := by
    have h0 : Tendsto (fun q : ℕ => (1 : ℝ) - m / q) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (m : ℝ))
    apply h0.congr'
    filter_upwards [eventually_gt_atTop m] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hcast : ((q - m : ℕ) : ℝ) = (q : ℝ) - m := by push_cast [Nat.cast_sub hq.le]; ring
    rw [hcast]
    field_simp
  have hB : Tendsto (fun q : ℕ => B q / B (q - m)) atTop (𝓝 1) := by
    simpa using Scalar.tendsto_div_of_tendsto_div h one_pos hratio
  have hr := hratio.inv₀ one_ne_zero
  have hF1 := (tendsto_normalizedForest h hap 1).comp (tendsto_sub_atTop_nat m)
  have hbase := ((hr.mul hB).mul hF1).const_mul
    ((L : ℝ) * (forestWeight μ (L - 1) m).toReal)
  simp only [inv_one, one_mul, Nat.cast_one] at hbase
  have hlim : (L : ℝ) * (forestWeight μ (L - 1) m).toReal *
      Scalar.stableDensity α 0 =
      (L : ℝ) * Scalar.stableDensity α 0 * (forestWeight μ (L - 1) m).toReal := by ring
  rw [hlim] at hbase
  apply hbase.congr'
  filter_upwards [eventually_gt_atTop (2 * m)] with q hq
  have hq1 : 1 ≤ q := by omega
  have hr1 : 1 ≤ q - m := by omega
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hr0 : ((q - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q - m ≠ 0 by omega)
  have hBq0 : B q ≠ 0 := (h.pos q hq1).ne'
  have hBr0 : B (q - m) ≠ 0 := (h.pos (q - m) hr1).ne'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Function.comp_apply]
  field_simp

private theorem condForest_complement_apply (μ : PMF ℕ) {L q m : ℕ} (hq : 2 * m < q) :
    (forestLaw μ.toMeasure L)[|forestSizeEvent L q]
      (forestLargestSubtreeComplementEvent L q m) =
      ((L : ℝ≥0∞) * forestWeight μ 1 (q - m) * forestWeight μ (L - 1) m) /
        forestWeight μ L q := by
  rw [cond_apply (measurableSet_forestSizeEvent L q),
    Set.inter_eq_right.mpr (fun F hF => hF.1),
    forestLaw_forestLargestSubtreeComplementEvent μ.toMeasure hq,
    forestLaw_forestSizeEvent, ENNReal.div_eq_inv_mul]
  simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]

private theorem rootModifiedCond_complement_apply {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    (μ : PMF ℕ) {q L m : ℕ} (hq : 2 * m < q) :
    rootModifiedCondSize μ₀ μ.toMeasure (q + 1)
      (rootDegreeLargestSubtreeComplementEvent (q + 1) L m) =
      (μ₀ {L} * ((L : ℝ≥0∞) * forestWeight μ 1 (q - m) *
        forestWeight μ (L - 1) m)) / rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1)) := by
  rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent (q + 1)),
    Set.inter_eq_right.mpr (fun T hT => hT.1),
    rootModifiedLaw_rootDegreeLargestSubtreeComplementEvent,
    forestLaw_forestLargestSubtreeComplementEvent μ.toMeasure hq, ENNReal.div_eq_inv_mul]
  simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _), mul_assoc]

/-- Conditioned on total size tending to infinity, the complement of the largest
member of a fixed `L`-tree forest converges to a `L - 1`-tree total size. -/
theorem tendsto_condForest_largestSubtreeComplement (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ) {L : ℕ}
    (hL : 1 ≤ L) (m : ℕ) :
    Tendsto (fun q : ℕ => (forestLaw μ.toMeasure L)[|forestSizeEvent L q]
      (forestLargestSubtreeComplementEvent L q m)) atTop
      (𝓝 (forestWeight μ (L - 1) m)) := by
  have htop : ∀ q : ℕ, (forestLaw μ.toMeasure L)[|forestSizeEvent L q]
      (forestLargestSubtreeComplementEvent L q m) ≠ ⊤ := by
    intro q
    by_cases hz : forestWeight μ L q = 0
    · rw [cond_eq_zero_of_meas_eq_zero (by
        rw [forestLaw_forestSizeEvent]
        simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hz)]
      simp
    · rw [cond_apply (measurableSet_forestSizeEvent L q),
        Set.inter_eq_right.mpr (fun F hF => hF.1), ← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_ne_top (measure_ne_top _ _) (by
        rw [forestLaw_forestSizeEvent]
        simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hz)
  apply (ENNReal.tendsto_toReal_iff htop (Scalar.forestWeight_ne_top μ (L - 1) m)).mp
  have hden := tendsto_normalizedForest h hap L
  have hdenpos : (L : ℝ) * Scalar.stableDensity α 0 ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (show L ≠ 0 by omega)
    · exact (Scalar.stableDensity_zero_pos h.alpha_mem).ne'
  have hratio := (tendsto_complementNumerator h hap (L := L) m).div hden hdenpos
  have hlim : ((L : ℝ) * Scalar.stableDensity α 0 * (forestWeight μ (L - 1) m).toReal) /
      ((L : ℝ) * Scalar.stableDensity α 0) = (forestWeight μ (L - 1) m).toReal := by
    field_simp [hdenpos, (Scalar.stableDensity_zero_pos h.alpha_mem).ne']
  rw [hlim] at hratio
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (2 * m)] with q hq
  have hq1 : 1 ≤ q := by omega
  have hBq0 : B q ≠ 0 := (h.pos q hq1).ne'
  rw [condForest_complement_apply μ hq, ENNReal.toReal_div]
  change ((q : ℝ) * B q *
      ((L : ℝ≥0∞) * forestWeight μ 1 (q - m) * forestWeight μ (L - 1) m).toReal) /
      ((q : ℝ) * B q * (forestWeight μ L q).toReal) = _
  by_cases hF : (forestWeight μ L q).toReal = 0
  · simp [hF]
  · field_simp [hF, hBq0, show (q : ℝ) ≠ 0 by positivity]

/-- Proposition 2.6 in [KortchemskiMarzouk2015]: the joint size-conditioned atom of root degree
`L ≥ 1` and largest-child complement `m` converges to the size-biased root atom times the
`(L - 1)`-forest weight. Null root atoms need no separate hypothesis. -/
theorem tendsto_rootModified_largestSubtreeComplement {μ₀ : Measure ℕ}
    [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ)
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤)
    {L : ℕ} (hL : 1 ≤ L) (m : ℕ) :
    Tendsto (fun n : ℕ => rootModifiedCondSize μ₀ μ.toMeasure n
      (rootDegreeLargestSubtreeComplementEvent n L m)) atTop
      (𝓝 ((L : ℝ≥0∞) * μ₀ {L} / offspringMean μ₀ * forestWeight μ (L - 1) m)) := by
  have htop : ∀ n : ℕ, rootModifiedCondSize μ₀ μ.toMeasure n
      (rootDegreeLargestSubtreeComplementEvent n L m) ≠ ⊤ := by
    intro n
    by_cases hz : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) = 0
    · rw [rootModifiedCondSize_eq_zero μ₀ μ.toMeasure hz]
      simp
    · rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent n),
        ← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_ne_top (measure_ne_top _ _) hz
  apply (ENNReal.tendsto_toReal_iff htop
    (ENNReal.mul_ne_top
      (ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
        (measure_ne_top _ _)) hm0) (Scalar.forestWeight_ne_top μ (L - 1) m))).mp

  have hden := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_rootModified_sizeNorm μ h hap hm0 hmfin)
  have hmean : 0 < (offspringMean μ₀).toReal := ENNReal.toReal_pos hm0 hmfin
  have hdenpos : (offspringMean μ₀).toReal * Scalar.stableDensity α 0 ≠ 0 :=
    (mul_pos hmean (Scalar.stableDensity_zero_pos h.alpha_mem)).ne'
  have hqr : Tendsto (fun q : ℕ => ((q + 1 : ℕ) : ℝ) / q) atTop (𝓝 1) := by
    have h0 : Tendsto (fun q : ℕ => (1 : ℝ) + 1 / q) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply h0.congr'
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    push_cast
    field_simp
  have hnum0 := ((hqr.mul (Scalar.tendsto_succ_div h)).mul
    (tendsto_complementNumerator h hap (L := L) m)).const_mul ((μ₀ {L}).toReal)
  simp only [one_mul] at hnum0
  have hnum : Tendsto (fun q : ℕ => (μ₀ {L}).toReal *
      (((q + 1 : ℕ) : ℝ) * B (q + 1) *
        ((L : ℝ≥0∞) * forestWeight μ 1 (q - m) * forestWeight μ (L - 1) m).toReal)) atTop
      (𝓝 ((μ₀ {L}).toReal *
        ((L : ℝ) * Scalar.stableDensity α 0 * (forestWeight μ (L - 1) m).toReal))) := by
    apply hnum0.congr'
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hBq : B q ≠ 0 := (h.pos q hq).ne'
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    field_simp
  have hratio := hnum.div hden hdenpos
  have hlim : (μ₀ {L}).toReal *
      ((L : ℝ) * Scalar.stableDensity α 0 * (forestWeight μ (L - 1) m).toReal) /
      ((offspringMean μ₀).toReal * Scalar.stableDensity α 0) =
      (((L : ℝ≥0∞) * μ₀ {L} / offspringMean μ₀ *
        forestWeight μ (L - 1) m).toReal) := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    field_simp [hdenpos, (Scalar.stableDensity_zero_pos h.alpha_mem).ne']
  rw [hlim] at hratio
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hratio.congr'
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (rootModifiedLaw_sizeEvent_ne_zero_eventually μ h hap hm0 hmfin),
    eventually_gt_atTop (2 * m)] with q hqZ hq
  rw [rootModifiedCond_complement_apply (μ₀ := μ₀) μ hq, ENNReal.toReal_div]
  have hq1 : 1 ≤ q := by omega
  have hn0 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hBnext : B (q + 1) ≠ 0 := (h.pos (q + 1) (by omega)).ne'
  have hZ : (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal ≠ 0 :=
    (ENNReal.toReal_pos hqZ (measure_ne_top _ _)).ne'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Pi.div_apply]
  field_simp [hn0, hBnext, hZ]

private noncomputable def normalizedLocalFactor (μ : PMF ℕ) (B : ℕ → ℝ)
    (q L : ℕ) : ℝ :=
  ((q + 1 : ℕ) : ℝ) / q * (B (q + 1) / B q) * localWalkTerm μ B q L

private theorem normalizedLocalFactor_nonneg_le {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : ℕ in atTop,
      ∀ L : ℕ, 0 ≤ normalizedLocalFactor μ B q L ∧
        normalizedLocalFactor μ B q L ≤ K := by
  obtain ⟨C, hC⟩ := Scalar.exists_walkProb_le h
  let D : ℝ := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (Scalar.tendsto_succ_div h) 2 (by norm_num)
  refine ⟨6 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with q hq L
  have hq1 : 1 ≤ q := (le_max_right _ _).trans hq
  have hqN : N ≤ q := (le_max_left _ _).trans hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hBq : 0 < B q := h.pos q hq1
  have hBnext : 0 < B (q + 1) := h.pos (q + 1) (by omega)
  have hR0 : 0 ≤ localWalkTerm μ B q L :=
    mul_nonneg hBq.le (Scalar.walkProb_nonneg μ _ _)
  have hR : localWalkTerm μ B q L ≤ D := by
    calc
      localWalkTerm μ B q L ≤ B q * (D / B q) := by
        apply mul_le_mul_of_nonneg_left _ hBq.le
        exact (hC q hq1 (-(L : ℤ))).trans (by gcongr; exact le_max_left C 1)
      _ = D := by field_simp
  have hBr : 0 ≤ B (q + 1) / B q := div_nonneg hBnext.le hBq.le
  have hBr3 : B (q + 1) / B q < 3 := by
    have hdist := hN q hqN
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.1 hdist).2]
  have hqr0 : 0 ≤ ((q + 1 : ℕ) : ℝ) / q := by positivity
  have hqr2 : ((q + 1 : ℕ) : ℝ) / q ≤ 2 := by
    rw [div_le_iff₀ hqR]
    exact_mod_cast (show q + 1 ≤ 2 * q by omega)
  constructor
  · exact mul_nonneg (mul_nonneg hqr0 hBr) hR0
  · have h1 : ((q + 1 : ℕ) : ℝ) / q * (B (q + 1) / B q) ≤ 2 * 3 :=
      mul_le_mul hqr2 hBr3.le hBr (by norm_num)
    calc
      normalizedLocalFactor μ B q L ≤ (2 * 3) * D :=
        mul_le_mul h1 hR hR0 (by positivity)
      _ = 6 * D := by ring

private theorem rootDegree_real_eq_norm {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    (μ : PMF ℕ) (B : ℕ → ℝ) {q L : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hBq : 0 < B q) (hBnext : 0 < B (q + 1)) :
    (rootModifiedCondSize μ₀ μ.toMeasure (q + 1) {T | degree T = L}).toReal =
      weightedRootAtom μ₀ L * normalizedLocalFactor μ B q L /
        (((q + 1 : ℕ) : ℝ) * B (q + 1) *
          (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal) := by
  rw [rootDegreeCond_apply, ENNReal.toReal_div]
  by_cases hZ : (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal = 0
  · have hzE : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1)) = 0 := by
      exact ((ENNReal.toReal_eq_zero_iff _).mp hZ).resolve_right (measure_ne_top _ _)
    simp [hzE]
  · have hn0 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkem : (q : ℝ) * (forestWeight (fun d => μ.toMeasure {d}) L q).toReal =
        (L : ℝ) * walkProb μ q (-(L : ℤ)) := by
      simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
        Scalar.natCast_mul_forestWeight_toReal μ hL q
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    simp only [normalizedLocalFactor]
    field_simp [hZ, hn0, hBnext.ne', hBq.ne', hq0]
    simp only [weightedRootAtom, localWalkTerm, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    linear_combination B q * (μ₀ {L}).toReal * hkem

private theorem le_tsum_nat_add_of_le {w : ℕ → ℝ} (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    {K L : ℕ} (hKL : K ≤ L) : w L ≤ ∑' i, w (i + K) := by
  have hu : Summable (fun _ : Unit => w L) :=
    summable_of_ne_finset_zero (s := {()}) (by intro x hx; simp at hx)
  have ht : Summable (fun i => w (i + K)) := (summable_nat_add_iff K).mpr hw
  have hle := Summable.tsum_le_tsum_of_inj (ι := Unit) (κ := ℕ)
    (f := fun _ : Unit => w L) (g := fun i => w (i + K)) (fun _ => L - K)
    (by intro a b _; exact Subsingleton.elim a b) (fun i _ => hw0 (i + K))
    (fun _ => by rw [Nat.sub_add_cancel hKL]) hu ht
  simpa using hle

/-- Root-degree convergence is uniform over all degrees, in real-distance form. -/
theorem tendsto_rootModified_rootDegree_uniform {μ₀ : Measure ℕ}
    [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ)
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L : ℕ,
      |(rootModifiedCondSize μ₀ μ.toMeasure n {T | degree T = L}).toReal -
        (Spine.sizeBiased μ₀ hm0 hmfin L).toReal| ≤ ε := by
  intro ε hε
  let w : ℕ → ℝ := weightedRootAtom μ₀
  let Dlim : ℝ := (offspringMean μ₀).toReal * Scalar.stableDensity α 0
  have hmean : 0 < (offspringMean μ₀).toReal := ENNReal.toReal_pos hm0 hmfin
  have hdensity : 0 < Scalar.stableDensity α 0 := Scalar.stableDensity_zero_pos h.alpha_mem
  have hDlim : 0 < Dlim := mul_pos hmean hdensity
  let d0 : ℝ := Dlim / 2
  have hd0 : 0 < d0 := by positivity
  obtain ⟨Kfac, hKfac, hfac⟩ := normalizedLocalFactor_nonneg_le h
  let η : ℝ := min ((offspringMean μ₀).toReal * ε / 4) (d0 * ε / (4 * Kfac))
  have hη : 0 < η := by positivity
  have htail := Metric.tendsto_atTop.1 (tendsto_sum_nat_add w) η hη
  obtain ⟨K, hK⟩ := htail
  have htailK : (∑' i, w (i + K)) < η := by
    have hh := hK K le_rfl
    have hw_nonneg : 0 ≤ ∑' i, w (i + K) :=
      tsum_nonneg fun i => ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hw_nonneg] at hh
    exact hh
  have hfin : ∀ L : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(rootModifiedCondSize μ₀ μ.toMeasure n {T | degree T = L}).toReal -
        (Spine.sizeBiased μ₀ hm0 hmfin L).toReal| ≤ ε / 2 := by
    intro L
    have hc := (ENNReal.tendsto_toReal ((Spine.sizeBiased μ₀ hm0 hmfin).apply_ne_top L)).comp
      (tendsto_rootModified_rootDegree μ h hap hm0 hmfin L)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc (ε / 2) (by positivity)
    exact ⟨N, fun n hn => by simpa [Real.dist_eq] using (hN n hn).le⟩
  choose Nf hNf using hfin
  let N0 : ℕ := (Finset.range K).sup Nf
  have hdev : ∀ᶠ q : ℕ in atTop, d0 < ((q + 1 : ℕ) : ℝ) * B (q + 1) *
      (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal := by
    have ht := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_rootModified_sizeNorm μ h hap hm0 hmfin)
    exact ht.eventually (lt_mem_nhds (show d0 < Dlim by change Dlim / 2 < Dlim; linarith))
  obtain ⟨Nfac, hNfac⟩ := hfac.exists_forall_of_atTop
  obtain ⟨Ndev, hNdev⟩ := hdev.exists_forall_of_atTop
  obtain ⟨NZ, hNZ⟩ := ((tendsto_add_atTop_nat 1).eventually
    (rootModifiedLaw_sizeEvent_ne_zero_eventually μ h hap hm0 hmfin)).exists_forall_of_atTop
  refine ⟨max N0 (max 1 (max K (max Nfac (max Ndev NZ)))) + 1, fun n hn L => ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hq1 : 1 ≤ q := by omega
  have hqN0 : N0 ≤ q := by omega
  have hfacq : ∀ L : ℕ, 0 ≤ normalizedLocalFactor μ B q L ∧
      normalizedLocalFactor μ B q L ≤ Kfac := hNfac q (by omega)
  have hqdev : d0 < ((q + 1 : ℕ) : ℝ) * B (q + 1) *
      (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal := hNdev q (by omega)
  have hqZ : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1)) ≠ 0 := hNZ q (by omega)
  have hdenpos : 0 < ((q + 1 : ℕ) : ℝ) * B (q + 1) *
      (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal := hd0.trans hqdev
  by_cases hLK : L < K
  · have hLN : Nf L ≤ q + 1 := by
      have hle : Nf L ≤ N0 := Finset.le_sup (f := Nf) (Finset.mem_range.mpr hLK)
      omega
    exact (hNf L (q + 1) hLN).trans (by linarith)
  · have hKL : K ≤ L := by omega
    by_cases hL0 : L = 0
    · subst L
      rw [rootDegreeCond_apply, ENNReal.toReal_div, Scalar.forestWeight_zero_left,
        ite_eq_right (by omega), mul_zero]
      simp
      exact hε.le
    · have hL1 : 1 ≤ L := by omega
      have hwL := le_tsum_nat_add_of_le (weightedRootAtom_summable hmfin)
        (fun i => ENNReal.toReal_nonneg) hKL
      have htailw : w L < η := hwL.trans_lt htailK
      have hS : (Spine.sizeBiased μ₀ hm0 hmfin L).toReal < ε / 4 := by
        rw [sizeBiased_toReal]
        have hwleft : w L < (offspringMean μ₀).toReal * ε / 4 :=
          htailw.trans_le (min_le_left _ _)
        calc
          w L / (offspringMean μ₀).toReal ≤ w L / (offspringMean μ₀).toReal := le_rfl
          _ < ε / 4 := by
            rw [div_lt_iff₀ hmean]
            nlinarith
      have hP : (rootModifiedCondSize μ₀ μ.toMeasure (q + 1) {T | degree T = L}).toReal <
          ε / 4 := by
        rw [rootDegree_real_eq_norm μ B hq1 hL1 (h.pos q hq1) (h.pos (q + 1) (by omega))]
        have hw0 : 0 ≤ w L := ENNReal.toReal_nonneg
        have hb : w L * normalizedLocalFactor μ B q L /
            (((q + 1 : ℕ) : ℝ) * B (q + 1) *
              (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal) ≤
            Kfac * w L / d0 := by
          rw [div_le_div_iff₀ hdenpos hd0]
          have hfacL := (hfacq L).2
          have hnonneg : 0 ≤ w L * normalizedLocalFactor μ B q L :=
            mul_nonneg hw0 (hfacq L).1
          calc
            w L * normalizedLocalFactor μ B q L * d0 ≤ w L * Kfac * d0 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfacL hw0) hd0.le
            _ = Kfac * w L * d0 := by ring
            _ ≤ Kfac * w L * (((q + 1 : ℕ) : ℝ) * B (q + 1) *
              (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal) :=
              mul_le_mul_of_nonneg_left hqdev.le (mul_nonneg hKfac.le hw0)
        have hwright : w L < d0 * ε / (4 * Kfac) := htailw.trans_le (min_le_right _ _)
        calc
          _ ≤ Kfac * w L / d0 := hb
          _ < ε / 4 := by
            rw [div_lt_iff₀ hd0]
            have hwright' : w L < (d0 * ε / 4) / Kfac := by
              convert hwright using 1; ring
            have hh := (lt_div_iff₀ hKfac).mp hwright'
            nlinarith
      have hP0 : 0 ≤ (rootModifiedCondSize μ₀ μ.toMeasure (q + 1)
          {T | degree T = L}).toReal := ENNReal.toReal_nonneg
      have hS0 : 0 ≤ (Spine.sizeBiased μ₀ hm0 hmfin L).toReal := ENNReal.toReal_nonneg
      rw [abs_le]
      constructor <;> linarith

end BGW.LocallyFinite
