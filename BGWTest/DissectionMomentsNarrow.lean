/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.Dissection.GaussianLimit
import BGW.Combinatorics.Dissection.MomentConvergence

/-!
# [CurienHaasKortchemski2015] dissection moment checks

The checks exercise the height tail, uniform diameter moments, and convergence of
diameter powers and a bounded continuous functional.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW.LocallyFinite BGW.MetricMeasure
open scoped ENNReal NNReal Topology

namespace BGWTest.DissectionGaussianLimitMoments

open BGW.Combinatorics.Dissection

attribute [local instance] ghMeasurableSpace ghBorelSpace

private theorem acceptance_diameter_pow {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun X => ghDiam X ^ p) ∧ ∀ X, 0 ≤ ghDiam X ^ p := by
  exact ⟨lipschitzWith_ghDiam.continuous.rpow_const fun _ => Or.inr hp,
    fun X => Real.rpow_nonneg Metric.diam_nonneg _⟩

private theorem acceptance_exp_functional :
    Continuous (fun X => 1 - Real.exp (-ghDiam X)) ∧
      (∀ X, 0 ≤ 1 - Real.exp (-ghDiam X)) ∧
      (∀ X, 1 - Real.exp (-ghDiam X) ≤ ghDiam X) := by
  refine ⟨(continuous_const.sub (Real.continuous_exp.comp
    lipschitzWith_ghDiam.continuous.neg)), fun X => ?_, fun X => ?_⟩
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr Metric.diam_nonneg))
  · linarith [Real.add_one_le_exp (-ghDiam X)]

private theorem acceptance_singleton :
    ghDiam (GromovHausdorff.toGHSpace PUnit.{1}) = 0 := by
  rw [ghDiam_toGHSpace]
  exact Metric.diam_subsingleton Set.subsingleton_univ

/-- Two distinct powers of the unplanted height-tail test theorem. -/
private theorem acceptance_two_height_powers (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : 0 < leafOnlyNormalizer μ n)
      (s : ℝ), 0 < s →
        ((leafOnlyPMF μ n h).toOuterMeasure {t |
          s * Real.sqrt (n : ℝ) ≤ (t.1.treeHeight : ℝ)}).toReal ≤ C / s ^ (1 : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : 0 < leafOnlyNormalizer μ n)
      (s : ℝ), 0 < s →
        ((leafOnlyPMF μ n h).toOuterMeasure {t |
          s * Real.sqrt (n : ℝ) ≤ (t.1.treeHeight : ℝ)}).toReal ≤ C / s ^ (2 : ℝ)) := by
  exact ⟨exists_leafConditionedHeight_polyTail μ hmean hμ1 hexp (q := 1) (by norm_num),
    exists_leafConditionedHeight_polyTail μ hmean hμ1 hexp (q := 2) (by norm_num)⟩

/-- Uniform finite-size `2 * p` moment bounds at `p = 1` and `p = 2`. -/
private theorem acceptance_two_moment_bounds (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (h : 0 < clockwiseDissectionNormalizer μ n),
        Integrable (fun X => ghDiam X ^ (2 * (1 : ℝ)))
          (clockwiseDissectionGHLaw μ hn h
            (polygonUnitScale (n + 1) (Nat.succ_pos _)) : Measure _) ∧
        (∫ X, ghDiam X ^ (2 * (1 : ℝ))
          ∂(clockwiseDissectionGHLaw μ hn h
            (polygonUnitScale (n + 1) (Nat.succ_pos _)) : Measure _)) ≤ C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (h : 0 < clockwiseDissectionNormalizer μ n),
        Integrable (fun X => ghDiam X ^ (2 * (2 : ℝ)))
          (clockwiseDissectionGHLaw μ hn h
            (polygonUnitScale (n + 1) (Nat.succ_pos _)) : Measure _) ∧
        (∫ X, ghDiam X ^ (2 * (2 : ℝ))
          ∂(clockwiseDissectionGHLaw μ hn h
            (polygonUnitScale (n + 1) (Nat.succ_pos _)) : Measure _)) ≤ C) := by
  exact ⟨exists_uniform_integral_diameter_rpow_bound μ hmean hμ1 hexp (p := 1) (by norm_num),
    exists_uniform_integral_diameter_rpow_bound μ hmean hμ1 hexp (p := 2) (by norm_num)⟩

/-- The polynomial factor times the actual stretched-exponential bad-event probability
vanishes along every admissible sequence. -/
private theorem acceptance_exceptional_contribution (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    Tendsto (fun j : ℕ => ((q j + 1 : ℕ) : ℝ) ^ k *
      ((clockwiseDissectionPMF μ (q j) (hμq j)).toOuterMeasure {D |
        let cgeo : Set.Ioi (0 : ℝ) :=
          ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
        letI := (ClockwiseDissection.graph_connected (hq j) D).metricSpace
        diameterRandomThreshold ε (q j + 1) (plantTree (clockwiseSuccessorDualTree (hq j) D).mirror) ≤
          GromovHausdorff.ghDist (Fin (q j + 1))
            (ScaledMetric cgeo
              (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree (hq j) D).mirror)))}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨a, C, c, ha, hC, hc, hbound⟩ :=
    ghDist_dissection_plantedLeafSpace_probability_le_stretchedExp μ hmean hμ1 hexp hε
  have hsucc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun j : ℕ => ((q j + 1 : ℕ) : ℝ) ^ a) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_rpow_atTop ha).comp (hsucc.comp hqtop)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / a) c hc).comp hpower
  have hupper : Tendsto (fun j : ℕ => ((q j + 1 : ℕ) : ℝ) ^ k *
      (C * Real.exp (-c * ((q j + 1 : ℕ) : ℝ) ^ a))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => ((q j + 1 : ℕ) : ℝ) ^ k *
        (C * Real.exp (-c * ((q j + 1 : ℕ) : ℝ) ^ a))) =
        (fun j : ℕ => C * ((((q j + 1 : ℕ) : ℝ) ^ a) ^ (k / a) *
          Real.exp (-c * ((q j + 1 : ℕ) : ℝ) ^ a))) := by
      funext j
      rw [← Real.rpow_mul (by positivity : 0 ≤ ((q j + 1 : ℕ) : ℝ)),
        mul_div_cancel₀ _ ha.ne']
      ring
    rw [heq]
    simpa only [Function.comp_def, mul_zero] using ht.const_mul C
  apply squeeze_zero (fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    ENNReal.toReal_nonneg) (fun j => ?_) hupper
  exact mul_le_mul_of_nonneg_left (hbound (q j) (hq j) (hμq j))
    (Real.rpow_nonneg (by positivity) _)

/-- Diameter-power convergence at `p = 1,2`, both dominated-function applications,
and the vanishing of both functionals at the singleton. -/
private theorem acceptance_moment_convergence (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) {p : ℝ} (hp : 0 < p) :
    ((∀ k, Integrable (fun X => ghDiam X ^ (1 : ℝ))
      (clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => ghDiam X ^ (1 : ℝ))
      (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _) ∧
    Tendsto (fun k => ∫ X, ghDiam X ^ (1 : ℝ)
      ∂(clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X ^ (1 : ℝ)
        ∂(scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
            (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _)))) ∧
    ((∀ k, Integrable (fun X => ghDiam X ^ (2 : ℝ))
      (clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => ghDiam X ^ (2 : ℝ))
      (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _) ∧
    Tendsto (fun k => ∫ X, ghDiam X ^ (2 : ℝ)
      ∂(clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X ^ (2 : ℝ)
        ∂(scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
            (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _)))) ∧
    ((∀ k, Integrable (fun X => ghDiam X ^ p)
      (clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => ghDiam X ^ p)
      (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _) ∧
    Tendsto (fun k => ∫ X, ghDiam X ^ p
      ∂(clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X ^ p
        ∂(scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
            (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _)))) ∧
    ((∀ k, Integrable (fun X => 1 - Real.exp (-ghDiam X))
      (clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => 1 - Real.exp (-ghDiam X))
      (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _) ∧
    Tendsto (fun k => ∫ X, 1 - Real.exp (-ghDiam X)
      ∂(clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, 1 - Real.exp (-ghDiam X)
        ∂(scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
            (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _)))) ∧
    ghDiam (GromovHausdorff.toGHSpace PUnit.{1}) ^ p = 0 ∧
    1 - Real.exp (-ghDiam (GromovHausdorff.toGHSpace PUnit.{1})) = 0 := by
  have hpow₁ := tendsto_dissection_integral_diameter_pow μ hmean hμ1 hexp hqtop hq hμq
    (p := 1) (by norm_num)
  have hpow₂ := tendsto_dissection_integral_diameter_pow μ hmean hμ1 hexp hqtop hq hμq
    (p := 2) (by norm_num)
  have hdom := tendsto_dissection_integral_of_diameter_bound μ hmean hμ1 hexp hqtop hq hμq
    (fun X => ghDiam X ^ p) (C := 1) (acceptance_diameter_pow hp.le).1
    (acceptance_diameter_pow hp.le).2 hp (fun X => by
      simpa only [one_mul] using le_refl (ghDiam X ^ p))
  have hexp := tendsto_dissection_integral_of_diameter_bound μ hmean hμ1 hexp hqtop hq hμq
    (fun X => 1 - Real.exp (-ghDiam X)) (C := 1) acceptance_exp_functional.1
    acceptance_exp_functional.2.1 (p := 1) (by norm_num) (fun X => by
      simpa only [one_mul, Real.rpow_one] using acceptance_exp_functional.2.2 X)
  refine ⟨hpow₁, hpow₂, hdom, hexp, ?_, ?_⟩
  · rw [acceptance_singleton, Real.zero_rpow hp.ne']
  · rw [acceptance_singleton]
    norm_num

private def smallWeights (b : ℕ) (p q r : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then p else if k = 2 then q else if k = b then r else 0

private def smallPMF (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0) (hsum : p + q + r = 1) : PMF ℕ :=
  PMF.ofFinset (smallWeights b p q r) {0, 2, b} (by
    have h0b : (0 : ℕ) ≠ b := by omega
    have h2b : (2 : ℕ) ≠ b := by omega
    have hb0 : b ≠ 0 := by omega
    have hb2 : b ≠ 2 := by omega
    simp [smallWeights, h0b, h2b, hb0, hb2, ← ENNReal.coe_add, ← add_assoc, hsum]) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallWeights, hk.1, hk.2.1, hk.2.2])

private def fairBinary : PMF ℕ :=
  smallPMF 3 (by decide) (1 / 2) (1 / 2) 0 (by norm_num)

private theorem smallPMF_integrable (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0)
    (hsum : p + q + r = 1) (f : ℕ → ℝ) :
    Integrable f (smallPMF b hb p q r hsum).toMeasure := by
  let μ := smallPMF b hb p q r hsum
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := {0, 2, b}) (fun k hk => ?_)]
  · exact ENNReal.sum_lt_top.2 fun k _ =>
      ENNReal.mul_lt_top (by simp) (μ.apply_ne_top k).lt_top
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallPMF, smallWeights, hk.1, hk.2.1, hk.2.2]

private theorem smallPMF_mean (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0)
    (hsum : p + q + r = 1) :
    offspringMean (smallPMF b hb p q r hsum).toMeasure = ↑(2 * q + b * r : ℝ≥0) := by
  rw [offspringMean_toMeasure, tsum_eq_sum (s := {0, 2, b}) (fun k hk => ?_)]
  · have h2b : (2 : ℕ) ≠ b := by omega
    have hb0 : b ≠ 0 := by omega
    have hb2 : b ≠ 2 := by omega
    simp [smallPMF, smallWeights, h2b, hb0, hb2, ENNReal.coe_add, ENNReal.coe_mul]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallPMF, smallWeights, hk.1, hk.2.1, hk.2.2]

private theorem fairBinary_critical : offspringMean fairBinary.toMeasure = 1 := by
  unfold fairBinary
  rw [smallPMF_mean]
  norm_num

private theorem fairBinary_noUnary : fairBinary 1 = 0 := by
  simp [fairBinary, smallPMF, smallWeights]

private theorem fairBinary_exponential :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) fairBinary.toMeasure :=
  ⟨1, by norm_num, smallPMF_integrable _ _ _ _ _ _ _⟩

private theorem leaf_degrees : BGW.PlaneTree.leaf.degrees = [0] := by decide

private def binaryComb : ℕ → BGW.PlaneTree
  | 0 => .leaf
  | n + 1 => .node [binaryComb n, .leaf]

private theorem binaryComb_spec (n : ℕ) :
    (binaryComb n).degreeCount 0 = n + 1 ∧ (binaryComb n).degreeCount 1 = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [BGW.PlaneTree.degreeCount] at ih
      constructor <;> simp [binaryComb, BGW.PlaneTree.degreeCount,
        BGW.PlaneTree.degrees_node, leaf_degrees, ih]

private theorem normalizer_pos_of_witness (μ : PMF ℕ) {n : ℕ} (t : BGW.PlaneTree)
    (ht : t.degreeCount 0 = n ∧ t.degreeCount 1 = 0)
    (hw : ∀ k ∈ t.degrees, μ k ≠ 0) : 0 < leafOnlyNormalizer μ n := by
  rw [leafOnlyNormalizer_pos_iff]
  refine ⟨⟨t, ht⟩, ?_⟩
  rw [leafOnlyWeight_def]
  exact (BGW.PlaneTree.weight_ne_zero_iff _ _).mpr hw

private theorem binaryComb_support (n : ℕ) (k : ℕ) (hk : k ∈ (binaryComb n).degrees) :
    fairBinary k ≠ 0 := by
  induction n with
  | zero =>
      have hk0 : k = 0 := by simpa [binaryComb, leaf_degrees] using hk
      subst k
      norm_num [fairBinary, smallPMF, smallWeights]
  | succ n ih =>
      simp [binaryComb, BGW.PlaneTree.degrees_node] at hk
      rcases hk with rfl | hk | hk
      · norm_num [fairBinary, smallPMF, smallWeights]
      · exact ih hk
      · have hk0 : k = 0 := by simpa [leaf_degrees] using hk
        subst k
        norm_num [fairBinary, smallPMF, smallWeights]

private theorem fairBinary_leafOnlyNormalizer_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < leafOnlyNormalizer fairBinary n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact normalizer_pos_of_witness fairBinary (binaryComb (k + 1))
    (by
      rw [show 2 + k = (k + 1) + 1 by omega]
      exact binaryComb_spec (k + 1)) (binaryComb_support _)

private theorem fairBinary_normalizer_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < clockwiseDissectionNormalizer fairBinary n :=
  clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos
    _ hn (fairBinary_leafOnlyNormalizer_pos n hn)

private theorem binarySequence_top : Tendsto (fun k : ℕ => k + 2) atTop atTop :=
  tendsto_add_atTop_nat 2

/-- Both concrete height tails along the fair-binary sequence `k + 2`. -/
private theorem acceptance_fairBinary_two_height_powers :
    (∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (s : ℝ), 0 < s →
        ((leafOnlyPMF fairBinary (k + 2)
          (fairBinary_leafOnlyNormalizer_pos (k + 2) (by omega))).toOuterMeasure {t |
            s * Real.sqrt ((k + 2 : ℕ) : ℝ) ≤ (t.1.treeHeight : ℝ)}).toReal ≤
          C / s ^ (1 : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (s : ℝ), 0 < s →
        ((leafOnlyPMF fairBinary (k + 2)
          (fairBinary_leafOnlyNormalizer_pos (k + 2) (by omega))).toOuterMeasure {t |
            s * Real.sqrt ((k + 2 : ℕ) : ℝ) ≤ (t.1.treeHeight : ℝ)}).toReal ≤
          C / s ^ (2 : ℝ)) := by
  obtain ⟨h₁, h₂⟩ := acceptance_two_height_powers fairBinary fairBinary_critical
    fairBinary_noUnary fairBinary_exponential
  constructor
  · obtain ⟨C, hC, htail⟩ := h₁
    exact ⟨C, hC, fun k s hs =>
      htail (k + 2) (fairBinary_leafOnlyNormalizer_pos (k + 2) (by omega)) s hs⟩
  · obtain ⟨C, hC, htail⟩ := h₂
    exact ⟨C, hC, fun k s hs =>
      htail (k + 2) (fairBinary_leafOnlyNormalizer_pos (k + 2) (by omega)) s hs⟩

/-- Both uniform diameter-moment bounds along the fair-binary sequence `k + 2`. -/
private theorem acceptance_fairBinary_two_moment_bounds :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        Integrable (fun X => ghDiam X ^ (2 * (1 : ℝ)))
          (clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
            (fairBinary_normalizer_pos (k + 2) (by omega))
            (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _) ∧
        (∫ X, ghDiam X ^ (2 * (1 : ℝ))
          ∂(clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
            (fairBinary_normalizer_pos (k + 2) (by omega))
            (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) ≤ C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        Integrable (fun X => ghDiam X ^ (2 * (2 : ℝ)))
          (clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
            (fairBinary_normalizer_pos (k + 2) (by omega))
            (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _) ∧
        (∫ X, ghDiam X ^ (2 * (2 : ℝ))
          ∂(clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
            (fairBinary_normalizer_pos (k + 2) (by omega))
            (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) ≤ C) := by
  obtain ⟨h₁, h₂⟩ := acceptance_two_moment_bounds fairBinary fairBinary_critical
    fairBinary_noUnary fairBinary_exponential
  constructor
  · obtain ⟨C, hC, hbound⟩ := h₁
    exact ⟨C, hC, fun k => hbound (k + 2) (by omega)
      (fairBinary_normalizer_pos (k + 2) (by omega))⟩
  · obtain ⟨C, hC, hbound⟩ := h₂
    exact ⟨C, hC, fun k => hbound (k + 2) (by omega)
      (fairBinary_normalizer_pos (k + 2) (by omega))⟩

/-- The concrete bad-event contribution with `ε = 1` and polynomial power one. -/
private theorem acceptance_fairBinary_exceptional_contribution :
    Tendsto (fun j : ℕ => ((j + 2 + 1 : ℕ) : ℝ) ^ (1 : ℝ) *
      ((clockwiseDissectionPMF fairBinary (j + 2)
        (fairBinary_normalizer_pos (j + 2) (by omega))).toOuterMeasure {D |
        let cgeo : Set.Ioi (0 : ℝ) :=
          ⟨meanGeodesicIncrement fairBinary.toMeasure,
            meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary⟩
        letI := (ClockwiseDissection.graph_connected (by omega : 2 ≤ j + 2) D).metricSpace
        diameterRandomThreshold 1 (j + 2 + 1)
            (plantTree (clockwiseSuccessorDualTree (by omega : 2 ≤ j + 2) D).mirror) ≤
          GromovHausdorff.ghDist (Fin (j + 2 + 1))
            (ScaledMetric cgeo (PlantedLeafPoint
              (plantTree (clockwiseSuccessorDualTree (by omega : 2 ≤ j + 2) D).mirror)))}).toReal)
      atTop (𝓝 0) := by
  exact acceptance_exceptional_contribution fairBinary fairBinary_critical fairBinary_noUnary
    fairBinary_exponential (q := fun k : ℕ => k + 2) binarySequence_top (fun k => by omega)
    (fun k => fairBinary_normalizer_pos (k + 2) (by omega)) (by norm_num) 1

/-- The complete fair-binary convergence tuple, including both dominated functionals. -/
private theorem acceptance_fairBinary_moment_convergence {p : ℝ} (hp : 0 < p) :
    ((∀ k, Integrable (fun X => ghDiam X ^ (1 : ℝ))
      (clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => ghDiam X ^ (1 : ℝ))
      (scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
          (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _) ∧
    Tendsto (fun k => ∫ X, ghDiam X ^ (1 : ℝ)
      ∂(clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X ^ (1 : ℝ)
        ∂(scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
            (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _)))) ∧
    ((∀ k, Integrable (fun X => ghDiam X ^ (2 : ℝ))
      (clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => ghDiam X ^ (2 : ℝ))
      (scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
          (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _) ∧
    Tendsto (fun k => ∫ X, ghDiam X ^ (2 : ℝ)
      ∂(clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X ^ (2 : ℝ)
        ∂(scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
            (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _)))) ∧
    ((∀ k, Integrable (fun X => ghDiam X ^ p)
      (clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => ghDiam X ^ p)
      (scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
          (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _) ∧
    Tendsto (fun k => ∫ X, ghDiam X ^ p
      ∂(clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X ^ p
        ∂(scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
            (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _)))) ∧
    ((∀ k, Integrable (fun X => 1 - Real.exp (-ghDiam X))
      (clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => 1 - Real.exp (-ghDiam X))
      (scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
          (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _) ∧
    Tendsto (fun k => ∫ X, 1 - Real.exp (-ghDiam X)
      ∂(clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, 1 - Real.exp (-ghDiam X)
        ∂(scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
            (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _)))) ∧
    ghDiam (GromovHausdorff.toGHSpace PUnit.{1}) ^ p = 0 ∧
    1 - Real.exp (-ghDiam (GromovHausdorff.toGHSpace PUnit.{1})) = 0 :=
  acceptance_moment_convergence fairBinary fairBinary_critical fairBinary_noUnary
    fairBinary_exponential (q := fun k : ℕ => k + 2) binarySequence_top (fun k => by omega)
    (fun k => fairBinary_normalizer_pos (k + 2) (by omega)) hp

private theorem acceptance_fairBinary_diameter_mean :
    Tendsto (fun k : ℕ => ∫ X, ghDiam X
      ∂(clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
        (fairBinary_normalizer_pos (k + 2) (by omega))
        (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X
        ∂(scaledCrtGHLaw (leafConditionedTreeScale fairBinary * meanGeodesicIncrement fairBinary.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos fairBinary fairBinary_critical fairBinary_noUnary
            fairBinary_exponential)
            (meanGeodesicIncrement_pos fairBinary fairBinary_critical fairBinary_noUnary)) : Measure _))) := by
  have h := acceptance_moment_convergence fairBinary fairBinary_critical fairBinary_noUnary
    fairBinary_exponential (q := fun k : ℕ => k + 2) binarySequence_top (fun k => by omega)
    (fun k => fairBinary_normalizer_pos (k + 2) (by omega)) (p := 1) (by norm_num)
  simpa only [Real.rpow_one] using h.1.2.2

end BGWTest.DissectionGaussianLimitMoments
