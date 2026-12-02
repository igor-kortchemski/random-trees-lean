/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Combinatorics.Dissection.GaussianLimit
import BGW.Combinatorics.Dissection.MomentConvergence

/-!
# Narrow consumer for the [CurienHaasKortchemski2015] Gaussian limit

The finite offspring fixtures exercise the scales, admissible sizes, GH diameter API, and the
empty-triangle geometry. The two library modules cover the public API; `import all` exposes
the private GH composition for the end-to-end test proof.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW.LocallyFinite BGW.MetricMeasure
open scoped ENNReal NNReal Topology

namespace BGWTest.DissectionGaussianLimit

open BGW.Combinatorics.Dissection

attribute [local instance] ghMeasurableSpace ghBorelSpace clockwiseDissectionDiscreteMeasurableSpace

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

private def ternary : PMF ℕ :=
  smallPMF 3 (by decide) (2 / 3) 0 (1 / 3) (by norm_num)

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

private theorem smallPMF_integral (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0)
    (hsum : p + q + r = 1) (f : ℕ → ℝ) :
    ∫ k, f k ∂(smallPMF b hb p q r hsum).toMeasure =
      (p : ℝ) * f 0 + (q : ℝ) * f 2 + (r : ℝ) * f b := by
  rw [integral_countable (smallPMF_integrable b hb p q r hsum f)]
  simp_rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul]
  rw [tsum_eq_sum (s := {0, 2, b}) (fun k hk => ?_)]
  · have h2b : (2 : ℕ) ≠ b := by omega
    have hb0 : b ≠ 0 := by omega
    have hb2 : b ≠ 2 := by omega
    rw [Finset.sum_insert (by simp [show (0 : ℕ) ≠ b by omega]),
      Finset.sum_insert (by simpa using h2b), Finset.sum_singleton]
    simp [smallPMF, smallWeights, hb0, hb2, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallPMF, smallWeights, hk.1, hk.2.1, hk.2.2]

private theorem smallPMF_even_three (p q r : ℝ≥0) (hsum : p + q + r = 1) :
    offspringEvenMass (smallPMF 3 (by decide) p q r hsum).toMeasure = ↑(p + q) := by
  rw [offspringEvenMass]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := {0, 1}) (fun k hk => ?_)]
  · simp [smallPMF, smallWeights, ← ENNReal.coe_add]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 : 2 * k ≠ 0 := by omega
    have h2 : 2 * k ≠ 2 := by omega
    have h3 : 2 * k ≠ 3 := by omega
    simp [smallPMF, smallWeights, h0, h2, h3]

private theorem fairBinary_critical : offspringMean fairBinary.toMeasure = 1 := by
  unfold fairBinary
  rw [smallPMF_mean]
  norm_num

private theorem ternary_critical : offspringMean ternary.toMeasure = 1 := by
  unfold ternary
  rw [smallPMF_mean]
  norm_num

private theorem fairBinary_noUnary : fairBinary 1 = 0 := by
  simp [fairBinary, smallPMF, smallWeights]

private theorem ternary_noUnary : ternary 1 = 0 := by
  simp [ternary, smallPMF, smallWeights]

private theorem fairBinary_exponential :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) fairBinary.toMeasure :=
  ⟨1, by norm_num, smallPMF_integrable _ _ _ _ _ _ _⟩

private theorem ternary_exponential :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) ternary.toMeasure :=
  ⟨1, by norm_num, smallPMF_integrable _ _ _ _ _ _ _⟩

private theorem fairBinary_variance :
    variance (fun k : ℕ => (k : ℝ)) fairBinary.toMeasure = 1 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable]
  unfold fairBinary
  rw [smallPMF_integral, smallPMF_integral]
  norm_num

private theorem fairBinary_center : meanGeodesicIncrement fairBinary.toMeasure = 1 / 3 := by
  have hev : offspringEvenMass fairBinary.toMeasure = 1 := by
    unfold fairBinary
    rw [smallPMF_even_three]
    norm_num
  rw [meanGeodesicIncrement, hev, fairBinary_variance,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [fairBinary, smallPMF, smallWeights]

private theorem fairBinary_treeScale : leafConditionedTreeScale fairBinary = 2 * Real.sqrt 2 := by
  have hμ0 : (fairBinary 0).toReal = 1 / 2 := by
    norm_num [fairBinary, smallPMF, smallWeights]
  rw [leafConditionedTreeScale_eq, fairBinary_variance, hμ0]
  rw [Real.sqrt_one, one_mul]
  have hs : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv]
  rw [hs, div_eq_mul_inv, inv_inv]

private theorem fairBinary_CRT_map :
    scaledCrtGHLaw (2 * Real.sqrt 2 / 3) (by positivity) =
      BGW.ContinuumTrees.VervaatBridge.law.map (fun e =>
        BGW.ContinuumTrees.Coding.forgetToGH
          (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace
            ((2 * Real.sqrt 2 / 3) • e))) :=
  scaledCrtGHLaw_eq_map _ _

private theorem fairBinary_treeLaw_scale :
    scaledCrtGHLaw (2 * Real.sqrt 2 / 3) (by positivity) =
      (BGW.ContinuumTrees.VervaatBridge.treeLaw.map
        (RootedMeasuredGHSpace.scale (Real.sqrt 2 / 3) (by positivity))).map
          BGW.ContinuumTrees.Coding.forgetToGH := by
  unfold scaledCrtGHLaw
  congr 3
  ring

private theorem binarySequence_top : Tendsto (fun k : ℕ => k + 2) atTop atTop :=
  tendsto_add_atTop_nat 2

private theorem ternarySequence_top : Tendsto (fun k : ℕ => 2 * k + 3) atTop atTop := by
  exact tendsto_atTop_mono
    (fun k : ℕ => show id k ≤ 2 * k + 3 by change k ≤ 2 * k + 3; omega) tendsto_id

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

private def ternaryComb : ℕ → BGW.PlaneTree
  | 0 => .node [.leaf, .leaf, .leaf]
  | k + 1 => .node [ternaryComb k, .leaf, .leaf]

private theorem ternaryComb_spec (k : ℕ) :
    (ternaryComb k).degreeCount 0 = 2 * k + 3 ∧ (ternaryComb k).degreeCount 1 = 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      simp only [BGW.PlaneTree.degreeCount] at ih
      constructor
      · simp [ternaryComb, BGW.PlaneTree.degreeCount,
          BGW.PlaneTree.degrees_node, leaf_degrees, ih]
        omega
      · simp [ternaryComb, BGW.PlaneTree.degreeCount,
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

private theorem ternaryComb_support (k : ℕ) (j : ℕ) (hj : j ∈ (ternaryComb k).degrees) :
    ternary j ≠ 0 := by
  induction k with
  | zero =>
      have hj03 : j = 3 ∨ j = 0 := by
        simpa [ternaryComb, BGW.PlaneTree.degrees_node, leaf_degrees] using hj
      rcases hj03 with rfl | rfl <;> norm_num [ternary, smallPMF, smallWeights]
  | succ k ih =>
      have hj' : j = 3 ∨ j ∈ (ternaryComb k).degrees ∨ j = 0 := by
        simpa [ternaryComb, BGW.PlaneTree.degrees_node, leaf_degrees] using hj
      rcases hj' with rfl | hj | rfl
      · norm_num [ternary, smallPMF, smallWeights]
      · exact ih hj
      · norm_num [ternary, smallPMF, smallWeights]

private theorem fairBinary_normalizer_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < clockwiseDissectionNormalizer fairBinary n := by
  apply clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos _ hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact normalizer_pos_of_witness fairBinary (binaryComb (k + 1))
    (by
      rw [show 2 + k = (k + 1) + 1 by omega]
      exact binaryComb_spec (k + 1)) (binaryComb_support _)

private theorem ternary_normalizer_pos (k : ℕ) :
    0 < clockwiseDissectionNormalizer ternary (2 * k + 3) := by
  apply clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos _ (by omega)
  exact normalizer_pos_of_witness ternary (ternaryComb k) (ternaryComb_spec k)
    (ternaryComb_support _)

private theorem test_ghScale_scaledCrtGHLaw (a : Set.Ioi (0 : ℝ)) (c : ℝ) (hc : 0 < c) :
    (scaledCrtGHLaw c hc).map (GaussianLimitAux.ghScale a) =
      scaledCrtGHLaw ((a : ℝ) * c) (mul_pos a.2 hc) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [scaledCrtGHLaw_eq_map, scaledCrtGHLaw_eq_map]
  change Measure.map (GaussianLimitAux.ghScale a)
    (Measure.map (fun e => BGW.ContinuumTrees.Coding.forgetToGH
      (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (c • e)))
      BGW.ContinuumTrees.VervaatBridge.law) =
    Measure.map (fun e => BGW.ContinuumTrees.Coding.forgetToGH
      (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (((a : ℝ) * c) • e)))
      BGW.ContinuumTrees.VervaatBridge.law
  erw [Measure.map_map (GaussianLimitAux.continuous_ghScale a).measurable
    (BGW.ContinuumTrees.Coding.continuous_forgetToGH.comp
      (BGW.ContinuumTrees.Coding.continuous_rootedMeasuredGHSpace.comp
        (continuous_id.const_smul c))).measurable]
  apply Measure.map_congr
  filter_upwards [] with e
  change GaussianLimitAux.ghScale a (BGW.ContinuumTrees.Coding.forgetToGH
    (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (c • e))) = _
  rw [GaussianLimitAux.ghScale_forgetToGH]
  have ha : 0 < (a : ℝ) := a.2
  erw [BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace_smul (c • e) (a : ℝ) ha]
  rw [smul_smul]
private theorem test_dist_clockwiseDissection_ghScale_leaf {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (u cgeo : Set.Ioi (0 : ℝ)) :
    letI := (ClockwiseDissection.graph_connected hn D).metricSpace
    dist (clockwiseDissectionGH hn D u)
      (GaussianLimitAux.ghScale cgeo (plantedLeafSpaceGH hn D u)) =
      (u : ℝ) * GromovHausdorff.ghDist (Fin (n + 1))
        (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))) := by
  let _ := (ClockwiseDissection.graph_connected hn D).metricSpace
  rw [clockwiseDissectionGH, plantedLeafSpaceGH, GaussianLimitAux.ghScale_toGHSpace,
    GaussianLimitAux.toGHSpace_scaledMetric_mul]
  have hprod : (⟨(cgeo : ℝ) * u, mul_pos cgeo.2 u.2⟩ : Set.Ioi (0 : ℝ)) =
      ⟨(u : ℝ) * cgeo, mul_pos u.2 cgeo.2⟩ := by
    apply Subtype.ext
    exact mul_comm _ _
  rw [hprod, ← GaussianLimitAux.toGHSpace_scaledMetric_mul u cgeo]
  change GromovHausdorff.ghDist (ScaledMetric u (Fin (n + 1)))
    (ScaledMetric u (ScaledMetric cgeo
      (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)))) = _
  rw [GaussianLimitAux.ghDist_scaledMetric_same]
private theorem test_dist_clockwiseDissection_ghScale_leaf_le {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (cgeo : Set.Ioi (0 : ℝ)) :
    letI := (ClockwiseDissection.graph_connected hn D).metricSpace
    ∀ {δ M : ℝ}, 0 < δ → 0 < M → 1 ≤ M →
      plantedDiam (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤ M * Real.sqrt (n + 1) →
      GromovHausdorff.ghDist (Fin (n + 1))
        (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))) <
        diameterRandomThreshold (δ / (2 * M)) (n + 1)
          (plantTree (clockwiseSuccessorDualTree hn D).mirror) →
      dist (clockwiseDissectionGH hn D (polygonUnitScale (n + 1) (Nat.succ_pos _)))
        (GaussianLimitAux.ghScale cgeo
          (plantedLeafSpaceGH hn D (polygonUnitScale (n + 1) (Nat.succ_pos _)))) ≤ δ / 2 := by
  intro δ M hδ hM hM1 hdiam hsupD
  let _ := (ClockwiseDissection.graph_connected hn D).metricSpace
  have hsqrt : 0 < Real.sqrt (n + 1) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos n)
  have hmax : max (plantedDiam (plantTree (clockwiseSuccessorDualTree hn D).mirror))
      (Real.sqrt (n + 1)) ≤ M * Real.sqrt (n + 1) := by
    apply max_le hdiam
    nlinarith
  rw [test_dist_clockwiseDissection_ghScale_leaf]
  calc
    (polygonUnitScale (n + 1) (Nat.succ_pos _) : ℝ) * GromovHausdorff.ghDist (Fin (n + 1))
        (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))) ≤
        (polygonUnitScale (n + 1) (Nat.succ_pos _) : ℝ) * diameterRandomThreshold (δ / (2 * M)) (n + 1)
          (plantTree (clockwiseSuccessorDualTree hn D).mirror) :=
      mul_le_mul_of_nonneg_left hsupD.le (polygonUnitScale (n + 1) (Nat.succ_pos _)).2.le
    _ ≤ (polygonUnitScale (n + 1) (Nat.succ_pos _) : ℝ) *
        ((δ / (2 * M)) * (M * Real.sqrt (n + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (polygonUnitScale (n + 1) (Nat.succ_pos _)).2.le
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hδ.le (by positivity))
      simpa only [Nat.cast_add, Nat.cast_one] using hmax
    _ = δ / 2 := by
      dsimp [polygonUnitScale]
      norm_num only [Nat.cast_add, Nat.cast_one]
      field_simp [hsqrt.ne', hM.ne']
private theorem test_clockwiseDissection_gh_error_subset (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hq : ∀ k, 2 ≤ q k) (k : ℕ)
    (b : ℕ → ℝ) (r : ℕ → Set.Ioi (0 : ℝ)) (c0 : Set.Ioi (0 : ℝ))
    (δ M K : ℝ) (hb : 0 < b k) (hδ : 0 < δ) (hM : 0 < M) (hM1 : 1 ≤ M) (hK : 0 < K)
    (hrk : (r k : ℝ) < 2 * (c0 : ℝ)) (hbr : (r k : ℝ) * Real.sqrt (q k + 1) = b k)
    (hKM0 : K * (2 * (c0 : ℝ)) < M)
    (hbdef : b k = BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2 q
      (fun k => BGW.StableTrees.Attraction.norming (BGW.StableTrees.stepLaw μ) 2 (q k)) k) :
    let cgeo : Set.Ioi (0 : ℝ) := ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
    let u := polygonUnitScale (q k + 1) (Nat.succ_pos _)
    let ε0 := δ / (2 * M)
    let S : Set (ClockwiseDissection (q k + 1)) := {D |
      letI := (ClockwiseDissection.graph_connected (hq k) D).metricSpace
      diameterRandomThreshold ε0 (q k + 1) (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror) ≤
        GromovHausdorff.ghDist (Fin (q k + 1))
          (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror)))}
    let T : Set (ClockwiseDissection (q k + 1)) := {D | K <
      2 * dist (GaussianLimitAux.plantGH (hq k) D
        (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k))
        (GromovHausdorff.toGHSpace PUnit.{1})}
    {D : ClockwiseDissection (q k + 1) | δ < dist (clockwiseDissectionGH (hq k) D u)
      (GaussianLimitAux.ghScale cgeo (plantedLeafSpaceGH (hq k) D u))} ⊆ S ∪ T := by
  dsimp only
  let cgeo : Set.Ioi (0 : ℝ) := ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
  let u := polygonUnitScale (q k + 1) (Nat.succ_pos _)
  let ε0 := δ / (2 * M)
  let S : Set (ClockwiseDissection (q k + 1)) := {D |
    letI := (ClockwiseDissection.graph_connected (hq k) D).metricSpace
    diameterRandomThreshold ε0 (q k + 1) (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror) ≤
      GromovHausdorff.ghDist (Fin (q k + 1))
        (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror)))}
  let T : Set (ClockwiseDissection (q k + 1)) := {D | K <
    2 * dist (GaussianLimitAux.plantGH (hq k) D
      (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k))
      (GromovHausdorff.toGHSpace PUnit.{1})}
  intro D hD
  let _ := (ClockwiseDissection.graph_connected (hq k) D).metricSpace
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hn
  have hsupD : GromovHausdorff.ghDist (Fin (q k + 1))
      (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror))) <
      diameterRandomThreshold ε0 (q k + 1) (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror) :=
    lt_of_not_ge hn.1
  have hrpos : 0 < (r k : ℝ) := (r k).2
  have hdiam : plantedDiam (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror) ≤
      M * Real.sqrt (q k + 1) := by
    by_contra! hlarge
    have hKM : K * (r k : ℝ) < M := by
      exact (mul_lt_mul_of_pos_left hrk hK).trans hKM0
    have hKr : K < M / (r k : ℝ) := (lt_div_iff₀ hrpos).2 hKM
    have hbr' : (r k : ℝ) * Real.sqrt ((q k + 1 : ℕ) : ℝ) = b k := by
      simpa only [Nat.cast_add, Nat.cast_one] using hbr
    have hlarge' : M * Real.sqrt ((q k + 1 : ℕ) : ℝ) <
        Metric.diam (Set.univ : Set (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror).1.Vertex) := by
      simpa only [Nat.cast_add, Nat.cast_one, plantedDiam] using hlarge
    have hradius := GaussianLimitAux.lt_ghRadius_of_large_diam
      (N := q k + 1) (clockwiseSuccessorDualTree (hq k) D).mirror hb hrpos hbr' hKr hlarge'
    apply hn.2
    have hsc : (⟨(b k)⁻¹, inv_pos.mpr hb⟩ : Set.Ioi (0 : ℝ)) =
        GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k := by
      apply Subtype.ext
      exact congrArg Inv.inv hbdef
    rw [hsc] at hradius
    exact hradius
  have hdist := test_dist_clockwiseDissection_ghScale_leaf_le (hq k) D cgeo hδ hM hM1 hdiam hsupD
  exact not_lt_of_ge (hdist.trans_lt (half_lt_self hδ)).le hD
private theorem acceptance_measureReal_bad_lt_of_subset_union {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (bad S T : Set Ω) (A η : ℝ)
    (hη : 0 < η) (hsub : bad ⊆ S ∪ T) (hs : (P : Measure Ω).real S ≤ A)
    (ht : (P : Measure Ω).real T < η / 4) (hA : A < η / 4) :
    (P : Measure Ω).real bad < η := by
  calc
    _ ≤ (P : Measure Ω).real S + (P : Measure Ω).real T :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le S T)
    _ < A + η / 4 := add_lt_add_of_le_of_lt hs ht
    _ < η / 4 + η / 4 := add_lt_add_of_lt_of_le hA (le_refl _)
    _ ≤ η := by linarith
private theorem test_clockwiseDissection_gh_error (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    let cgeo : Set.Ioi (0 : ℝ) :=
      ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
    ∀ δ > 0, Tendsto (fun k =>
      (GaussianLimitAux.dissectionProbability μ (hμq k) : Measure (ClockwiseDissection (q k + 1))).real
        {D | δ < dist (clockwiseDissectionGH (hq k) D (polygonUnitScale (q k + 1) (Nat.succ_pos _)))
          (GaussianLimitAux.ghScale cgeo (plantedLeafSpaceGH (hq k) D
            (polygonUnitScale (q k + 1) (Nat.succ_pos _))))}) atTop (𝓝 0) := by
  dsimp only
  let cgeo : Set.Ioi (0 : ℝ) :=
    ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
  let b : ℕ → ℝ := fun k =>
    BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2 q
      (fun k => BGW.StableTrees.Attraction.norming (BGW.StableTrees.stepLaw μ) 2 (q k)) k
  let c0 : Set.Ioi (0 : ℝ) :=
    ⟨leafConditionedTreeScale μ / Real.sqrt 2, div_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
      (Real.sqrt_pos.2 (by norm_num))⟩
  have hbpos (k : ℕ) : 0 < b k := by
    have h : 0 < (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k : ℝ) :=
      (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k).2
    apply inv_pos.mp
    simpa only [b, GaussianLimitAux.leafContourScale] using h
  let r : ℕ → Set.Ioi (0 : ℝ) := fun k =>
    ⟨b k / Real.sqrt (q k + 1), div_pos (hbpos k)
      (Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos (q k)))⟩
  have hr : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 (c0 : ℝ)) := by
    obtain ⟨_, _, hscale, _⟩ := GaussianLimitAux.leafScalar_asymptotics
      μ hmean hμ1 hexp hqtop hq
    dsimp only [r, c0, b, leafConditionedTreeScale]
    rw [← GaussianLimitAux.variance_stepLaw_offspring μ hmean]
    simpa only [div_eq_mul_inv, one_div, one_mul] using hscale
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, htail⟩ := GaussianLimitAux.tight_plantTree_ghRadius
    μ hmean hμ1 hexp hqtop hq hμq (η / 4) (by positivity)
  let M : ℝ := 4 * (c0 : ℝ) * K + 1
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have hcpos : 0 < (c0 : ℝ) := c0.2
    nlinarith [mul_nonneg hcpos.le hK.le]
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  obtain ⟨a, C, c, ha, hC, hc, hbound⟩ := ghDist_dissection_plantedLeafSpace_probability_le_stretchedExp
    μ hmean hμ1 hexp (div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 2) hM))
  have hN : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun k => ((q k + 1 : ℕ) : ℝ) ^ a) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_rpow_atTop ha).comp (hN.comp hqtop)
  have hexp0 : Tendsto (fun k => C * Real.exp (-c * ((q k + 1 : ℕ) : ℝ) ^ a))
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hc hpower)
    simpa only [Function.comp_def, neg_mul, mul_zero] using he.const_mul C
  have hr2 : ∀ᶠ k in atTop, (r k : ℝ) < 2 * (c0 : ℝ) := by
    apply hr.eventually_lt_const
    have h : 0 < (c0 : ℝ) := c0.2
    linarith
  filter_upwards [hexp0.eventually_lt_const (show (0 : ℝ) < η / 4 by positivity), hr2]
    with k hk hrk
  have hsup := hbound (q k) (hq k) (hμq k)
  dsimp only at hsup
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have houter (A : Set (ClockwiseDissection (q k + 1))) :
      (GaussianLimitAux.dissectionProbability μ (hμq k) :
        Measure (ClockwiseDissection (q k + 1))).real A =
      ((clockwiseDissectionPMF μ (q k) (hμq k)).toOuterMeasure A).toReal := by
    change ((clockwiseDissectionPMF μ (q k) (hμq k)).toMeasure A).toReal = _
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply
      (clockwiseDissectionPMF μ (q k) (hμq k)) MeasurableSet.of_discrete]
  let u := polygonUnitScale (q k + 1) (Nat.succ_pos _)
  let ε0 := δ / (2 * M)
  let S : Set (ClockwiseDissection (q k + 1)) := {D |
    letI := (ClockwiseDissection.graph_connected (hq k) D).metricSpace
    diameterRandomThreshold ε0 (q k + 1) (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror) ≤
      GromovHausdorff.ghDist (Fin (q k + 1))
        (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror)))}
  let T : Set (ClockwiseDissection (q k + 1)) := {D | K <
    2 * dist (GaussianLimitAux.plantGH (hq k) D
      (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k))
      (GromovHausdorff.toGHSpace PUnit.{1})}
  have hbr : (r k : ℝ) * Real.sqrt (q k + 1) = b k := by
    dsimp [r]
    field_simp [Real.sqrt_ne_zero'.2 (show (0 : ℝ) < q k + 1 by positivity)]
  have hKM0 : K * (2 * (c0 : ℝ)) < M := by
    dsimp [M]
    have hcpos : 0 < (c0 : ℝ) := c0.2
    nlinarith [mul_pos hcpos hK]
  have hsub : {D : ClockwiseDissection (q k + 1) | δ < dist
      (clockwiseDissectionGH (hq k) D u)
      (GaussianLimitAux.ghScale cgeo (plantedLeafSpaceGH (hq k) D u))} ⊆ S ∪ T := by
    exact test_clockwiseDissection_gh_error_subset μ hmean hμ1 hexp hq k (b := b) (r := r)
      (c0 := c0) (δ := δ) (M := M) (K := K) (hbpos k) hδ hM hM1 hK hrk hbr hKM0 rfl
  have ht : (GaussianLimitAux.dissectionProbability μ (hμq k) :
      Measure (ClockwiseDissection (q k + 1))).real T < η / 4 := by
    simpa only [T] using htail k
  have hs : (GaussianLimitAux.dissectionProbability μ (hμq k) :
      Measure (ClockwiseDissection (q k + 1))).real S ≤
      C * Real.exp (-c * ((q k + 1 : ℕ) : ℝ) ^ a) := by
    rw [houter S]
    simpa only [ε0] using hsup
  exact acceptance_measureReal_bad_lt_of_subset_union _ _ S T _ η hη hsub hs ht hk
/-- [CurienHaasKortchemski2015] `thm:main`: the Gaussian GH limit of a normalized Boltzmann
dissection. -/
private theorem acceptanceDissectionGhTendsto_sameLaw (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    Tendsto (fun k => clockwiseDissectionGHLaw μ (hq k) (hμq k)
      (polygonUnitScale (q k + 1) (Nat.succ_pos _))) atTop
      (𝓝 (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)))) := by
  let cgeo : Set.Ioi (0 : ℝ) :=
    ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
  have hGlim0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (plantedLeafSpaceGHLaw_tendsto μ hmean hμ1 hexp hqtop hq hμq)
    (GaussianLimitAux.continuous_ghScale cgeo)
  rw [test_ghScale_scaledCrtGHLaw] at hGlim0
  have hGlim1 : Tendsto (fun k => (plantedLeafSpaceGHLaw μ (hq k) (hμq k)
      (polygonUnitScale (q k + 1) (Nat.succ_pos _))).map (GaussianLimitAux.ghScale cgeo)) atTop
      (𝓝 (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)))) := by
    simpa only [cgeo, mul_comm] using hGlim0
  have hGlim : Tendsto (fun k => (GaussianLimitAux.dissectionProbability μ (hμq k)).map
      (fun D => GaussianLimitAux.ghScale cgeo (plantedLeafSpaceGH (hq k) D
        (polygonUnitScale (q k + 1) (Nat.succ_pos _))))) atTop
      (𝓝 (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)))) := by
    apply hGlim1.congr
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (GaussianLimitAux.ghScale cgeo)
      ((clockwiseDissectionPMF μ (q k) (hμq k)).map (fun D => plantedLeafSpaceGH (hq k) D
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)))).toMeasure =
      Measure.map (fun D => GaussianLimitAux.ghScale cgeo (plantedLeafSpaceGH (hq k) D
        (polygonUnitScale (q k + 1) (Nat.succ_pos _))))
      (clockwiseDissectionPMF μ (q k) (hμq k)).toMeasure
    rw [show ((clockwiseDissectionPMF μ (q k) (hμq k)).map (fun D => plantedLeafSpaceGH (hq k) D
      (polygonUnitScale (q k + 1) (Nat.succ_pos _)))).toMeasure =
      (clockwiseDissectionPMF μ (q k) (hμq k)).toMeasure.map (fun D => plantedLeafSpaceGH (hq k) D
        (polygonUnitScale (q k + 1) (Nat.succ_pos _))) from
      (PMF.toMeasure_map (α := ClockwiseDissection (q k + 1)) (β := GromovHausdorff.GHSpace)
        _ _ (measurable_of_countable _)).symm]
    rw [Measure.map_map (GaussianLimitAux.continuous_ghScale cgeo).measurable
      (measurable_of_countable _)]
    rfl
  have hFlaw (k : ℕ) : (GaussianLimitAux.dissectionProbability μ (hμq k)).map
      (fun D => clockwiseDissectionGH (hq k) D (polygonUnitScale (q k + 1) (Nat.succ_pos _))) =
      clockwiseDissectionGHLaw μ (hq k) (hμq k) (polygonUnitScale (q k + 1) (Nat.succ_pos _)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact PMF.toMeasure_map (α := ClockwiseDissection (q k + 1)) (β := GromovHausdorff.GHSpace)
      _ _ (measurable_of_countable _)
  refine (BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (μ := fun k => GaussianLimitAux.dissectionProbability μ (hμq k))
    (F := fun k D => clockwiseDissectionGH (hq k) D (polygonUnitScale (q k + 1) (Nat.succ_pos _)))
    (G := fun k D => GaussianLimitAux.ghScale cgeo (plantedLeafSpaceGH (hq k) D
      (polygonUnitScale (q k + 1) (Nat.succ_pos _))))
    (fun k => measurable_of_countable _) (fun k => measurable_of_countable _)
    (test_clockwiseDissection_gh_error μ hmean hμ1 hexp hqtop hq hμq) hGlim).congr'
    (Filter.Eventually.of_forall hFlaw)

private theorem acceptance_ternary_gh_tendsto :
    Tendsto (fun k => clockwiseDissectionGHLaw ternary (by omega : 2 ≤ 2 * k + 3)
      (ternary_normalizer_pos k) (polygonUnitScale (2 * k + 3 + 1) (Nat.succ_pos _))) atTop
      (𝓝 (scaledCrtGHLaw (leafConditionedTreeScale ternary * meanGeodesicIncrement ternary.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos ternary ternary_critical ternary_noUnary ternary_exponential)
          (meanGeodesicIncrement_pos ternary ternary_critical ternary_noUnary)))) := by
  exact acceptanceDissectionGhTendsto_sameLaw ternary ternary_critical ternary_noUnary
    ternary_exponential ternarySequence_top (fun k => by omega) ternary_normalizer_pos

private theorem acceptance_fairBinary_gh_tendsto :
    Tendsto (fun k => clockwiseDissectionGHLaw fairBinary (by omega : 2 ≤ k + 2)
      (fairBinary_normalizer_pos (k + 2) (by omega))
      (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _))) atTop
      (𝓝 (scaledCrtGHLaw (2 * Real.sqrt 2 / 3) (by positivity))) := by
  have h := acceptanceDissectionGhTendsto_sameLaw fairBinary fairBinary_critical
    fairBinary_noUnary fairBinary_exponential (q := fun k : ℕ => k + 2)
    binarySequence_top (fun k => by omega)
    (fun k => fairBinary_normalizer_pos (k + 2) (by omega))
  simp only [fairBinary_treeScale, fairBinary_center] at h
  have heq : 2 * Real.sqrt 2 * (1 / 3) = 2 * Real.sqrt 2 / 3 := by ring
  simpa only [heq] using h

private theorem acceptance_leafTree_gh_tendsto :
    Tendsto (fun k => plantedLeafSpaceGHLaw fairBinary (by omega : 2 ≤ k + 2)
      (fairBinary_normalizer_pos (k + 2) (by omega))
      (polygonUnitScale (k + 2 + 1) (Nat.succ_pos _))) atTop
      (𝓝 (scaledCrtGHLaw (2 * Real.sqrt 2) (by positivity))) := by
  have h := plantedLeafSpaceGHLaw_tendsto fairBinary fairBinary_critical fairBinary_noUnary
    fairBinary_exponential (tendsto_add_atTop_nat 2) (fun k => by omega)
    (fun k => fairBinary_normalizer_pos (k + 2) (by omega))
  simp only [fairBinary_treeScale] at h
  exact h

private theorem sum_degrees_ternary (ds : List ℕ)
    (hd : ∀ d ∈ ds, d = 0 ∨ d = 3) :
    ds.sum + 3 * ds.count 0 = 3 * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
      have h := ih fun k hk => hd k (List.mem_cons_of_mem _ hk)
      rcases hd d (by simp) with rfl | rfl <;> simp <;> omega

private theorem ternary_four_leafNormalizer : leafOnlyNormalizer ternary 4 = 0 := by
  apply le_antisymm _ zero_le
  by_contra! hp
  obtain ⟨t, ht⟩ := (leafOnlyNormalizer_pos_iff _ _).mp hp
  have hs := sum_degrees_ternary t.1.degrees (fun d hd => by
    have hn := (BGW.PlaneTree.weight_ne_zero_iff _ _).mp ht d hd
    by_contra! hx
    apply hn
    simp [ternary, smallPMF, smallWeights, hx.1, hx.2])
  rw [BGW.PlaneTree.length_degrees] at hs
  have hsum := BGW.PlaneTree.sum_degrees_add_one t.1
  have hleaves : t.1.degrees.count 0 = 4 := t.2.1
  omega

private theorem ternary_four_normalizer : clockwiseDissectionNormalizer ternary 4 = 0 := by
  rw [clockwiseDissectionNormalizer_eq]
  have h := ternary_four_leafNormalizer
  rw [leafOnlyNormalizer_eq ternary (by decide)] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num [ternary, smallPMF, smallWeights])

private theorem test_ghDiam_continuous_measurable :
    Continuous ghDiam ∧ Measurable ghDiam :=
  ⟨lipschitzWith_ghDiam.continuous, lipschitzWith_ghDiam.continuous.measurable⟩

private theorem test_oneEdge_ghDiam :
    letI := (SimpleGraph.connected_top (V := Fin 2)).metricSpace
    ghDiam (GromovHausdorff.toGHSpace (Fin 2)) = 1 := by
  let _ := (SimpleGraph.connected_top (V := Fin 2)).metricSpace
  rw [ghDiam_toGHSpace]
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le zero_le_one
    intro x _ y _
    change ((⊤ : SimpleGraph (Fin 2)).dist x y : ℝ) ≤ 1
    by_cases h : x = y <;> simp [SimpleGraph.dist_top, h]
  · have h : dist (0 : Fin 2) 1 ≤ Metric.diam (Set.univ : Set (Fin 2)) :=
      Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ 0) (Set.mem_univ 1)
    change ((⊤ : SimpleGraph (Fin 2)).dist 0 1 : ℝ) ≤ _ at h
    simpa [SimpleGraph.dist_top, show (0 : Fin 2) ≠ 1 by decide] using h

local notation "E₂" => reflectToClockwise (PolygonDissection.empty 2)
local notation "hn₂" => (Nat.le_refl 2)
local notation "T₂" => (plantTree (BGW.PlaneTree.mirror (clockwiseSuccessorDualTree hn₂ E₂)))
local notation "c½" => (⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ))

private def acceptance_triangle_fairScale : Set.Ioi (0 : ℝ) :=
  ⟨meanGeodesicIncrement fairBinary.toMeasure, by rw [fairBinary_center]; norm_num⟩

private theorem acceptance_triangle_fairScale_val :
    (acceptance_triangle_fairScale : ℝ) = 1 / 3 := fairBinary_center

private theorem acceptance_dual_triangle : (clockwiseSuccessorDualTree hn₂ E₂).mirror =
    BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf] := by
  rw [clockwiseSuccessorDualTree_reflectToClockwise, dualTree_empty, BGW.PlaneTree.leafStar_eq]
  simp [BGW.PlaneTree.mirror_node, BGW.PlaneTree.leaf]

private theorem acceptance_triangle_leaf_address (l : PlantedLeafPoint T₂) :
    l.1.1 = [] ∨ l.1.1 = [0, 0] ∨ l.1.1 = [0, 1] := by
  rcases l with ⟨⟨u, hu⟩, hp⟩
  have hmem := (BGW.PlaneTree.mem_vertices_iff T₂.1 u).mpr hu
  rw [acceptance_dual_triangle] at hmem
  simp [plantTree, BGW.PlaneTree.plant, BGW.PlaneTree.vertices_node,
    BGW.PlaneTree.leaf] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · simp [BGW.PlaneTree.IsLeaf, plantTree, BGW.PlaneTree.plant] at hp
    have hsize := congrArg BGW.PlaneTree.size hp
    rw [dualTree_empty, BGW.PlaneTree.leafStar_eq] at hsize
    simp [BGW.PlaneTree.mirror_node, BGW.PlaneTree.size_node, BGW.PlaneTree.leaf] at hsize
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem acceptance_triangle_leaf_dist {x y : PlantedLeafPoint T₂} (hne : x ≠ y) :
    dist x.1 y.1 = 2 := by
  have hx := acceptance_triangle_leaf_address x
  have hy := acceptance_triangle_leaf_address y
  rw [BGW.PlaneTree.dist_vertex_eq_graphDist]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  all_goals rw [hx, hy]
  all_goals
    try (exfalso; exact hne (PlantedLeafPoint.ext (Subtype.ext (hx.trans hy.symm))))
  all_goals norm_num [BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]

private theorem acceptance_triangle_leaf_dist_le (x y : PlantedLeafPoint T₂) :
    dist x y ≤ 2 := by
  by_cases hxy : x = y
  · subst y; simp
  · rw [PlantedLeafPoint.dist_eq, acceptance_triangle_leaf_dist hxy]

private theorem acceptance_triangle_graph_dist {k l : Fin 3} (hne : k ≠ l) :
    (ClockwiseDissection.graph hn₂ E₂).dist k l = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj, ClockwiseDissection.graph_adj]
  fin_cases k <;> fin_cases l <;>
    simp_all [IsEdge, IsBoundary, boundarySide, reflectToClockwise, reflect] <;> decide

private theorem acceptance_triangle_abs (c : Set.Ioi (0 : ℝ)) (k l : Fin 3) :
    |((ClockwiseDissection.graph hn₂ E₂).dist k l : ℝ) - (c : ℝ) *
      dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) k) ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) l)| =
      if k = l then 0 else |1 - 2 * (c : ℝ)| := by
  by_cases hkl : k = l
  · subst l; simp
  · rw [acceptance_triangle_graph_dist hkl, PlantedLeafPoint.dist_eq,
      acceptance_triangle_leaf_dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂).injective.ne hkl)]
    simp only [hkl, ↓reduceIte]
    norm_num
    ring_nf

/-- The actual empty-triangle distortion, at every positive scale. -/
private theorem acceptance_triangle_distortion (c : Set.Ioi (0 : ℝ)) :
    clockwiseBoundaryDistortion hn₂ E₂ c = |1 - 2 * (c : ℝ)| := by
  apply le_antisymm
  · apply clockwiseBoundaryDistortion_le
    intro k l
    rw [acceptance_triangle_abs]
    split_ifs <;> simp
  · have h := abs_clockwiseGraph_dist_sub_scaledLeafDist_le hn₂ E₂ c 0 1
    rw [acceptance_triangle_abs] at h
    simpa using h

private theorem acceptance_triangle_dissection_diam :
    letI := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
    Metric.diam (Set.univ : Set (Fin 3)) = 1 := by
  let _ := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le zero_le_one
    intro x _ y _
    by_cases hxy : x = y
    · subst y; simp
    · change ((ClockwiseDissection.graph hn₂ E₂).dist x y : ℝ) ≤ 1
      rw [acceptance_triangle_graph_dist hxy]
      norm_num
  · have h : dist (0 : Fin 3) (1 : Fin 3) ≤ Metric.diam (Set.univ : Set (Fin 3)) :=
      Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ 0) (Set.mem_univ 1)
    change ((ClockwiseDissection.graph hn₂ E₂).dist 0 1 : ℝ) ≤ _ at h
    rw [acceptance_triangle_graph_dist (by decide)] at h
    norm_num at h
    exact h

private theorem acceptance_emptyTriangle_normalizedDiam :
    ghDiam (clockwiseDissectionGH hn₂ E₂ (polygonUnitScale 3 (by decide))) =
      1 / Real.sqrt 3 := by
  let _ := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
  let c := polygonUnitScale 3 (by decide)
  rw [clockwiseDissectionGH, ghDiam_toGHSpace]
  change Metric.diam (Set.univ : Set (ScaledMetric c (Fin 3))) = _
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x _ y _
    change (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) ≤ _
    have h := Metric.dist_le_diam_of_mem Set.finite_univ.isBounded
      (Set.mem_univ (ScaledMetric.ofScaled c x)) (Set.mem_univ (ScaledMetric.ofScaled c y))
    rw [acceptance_triangle_dissection_diam] at h
    simpa [c, polygonUnitScale, one_div] using mul_le_mul_of_nonneg_left h c.2.le
  · let _ : Finite (ScaledMetric c (Fin 3)) :=
      Finite.of_injective _ (ScaledMetric.equiv c (Fin 3)).symm.injective
    have h := Metric.dist_le_diam_of_mem Set.finite_univ.isBounded
      (Set.mem_univ (ScaledMetric.toScaled c (0 : Fin 3)))
      (Set.mem_univ (ScaledMetric.toScaled c (1 : Fin 3)))
    rw [ScaledMetric.dist_toScaled] at h
    change (c : ℝ) * ((ClockwiseDissection.graph hn₂ E₂).dist 0 1 : ℝ) ≤ _ at h
    rw [acceptance_triangle_graph_dist (by decide)] at h
    simpa [c, polygonUnitScale, one_div] using h

private theorem acceptance_triangle_scaled_diam (c : Set.Ioi (0 : ℝ)) :
    Metric.diam (Set.univ : Set (ScaledMetric c (PlantedLeafPoint T₂))) =
      2 * (c : ℝ) := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg (by norm_num) c.property.le)
    intro x _ y _
    change (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) ≤ _
    calc
      _ ≤ (c : ℝ) * 2 := mul_le_mul_of_nonneg_left
        (acceptance_triangle_leaf_dist_le _ _) c.property.le
      _ = 2 * (c : ℝ) := by ring
  · have h := Metric.dist_le_diam_of_mem (isCompact_univ : IsCompact
      (Set.univ : Set (ScaledMetric c (PlantedLeafPoint T₂)))).isBounded
      (Set.mem_univ (ScaledMetric.toScaled c ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) 0)))
      (Set.mem_univ (ScaledMetric.toScaled c ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) 1)))
    rw [ScaledMetric.dist_toScaled, PlantedLeafPoint.dist_eq,
      acceptance_triangle_leaf_dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂).injective.ne
        (by decide : (0 : Fin 3) ≠ 1))] at h
    linarith

private theorem acceptance_triangle_gh_lower (c : Set.Ioi (0 : ℝ)) :
    letI := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
    |1 - 2 * (c : ℝ)| / 2 ≤
      GromovHausdorff.ghDist (Fin 3) (ScaledMetric c (PlantedLeafPoint T₂)) := by
  let _ := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
  have h := lipschitzWith_ghDiam.dist_le_mul
    (GromovHausdorff.toGHSpace (Fin 3))
    (GromovHausdorff.toGHSpace (ScaledMetric c (PlantedLeafPoint T₂)))
  rw [ghDiam_toGHSpace, ghDiam_toGHSpace, acceptance_triangle_dissection_diam,
    acceptance_triangle_scaled_diam, Real.dist_eq] at h
  change |1 - 2 * (c : ℝ)| ≤
    2 * GromovHausdorff.ghDist (Fin 3) (ScaledMetric c (PlantedLeafPoint T₂)) at h
  linarith

private theorem acceptance_triangle_vertex_address (v : T₂.1.Vertex) :
    v.1 = [] ∨ v.1 = [0] ∨ v.1 = [0, 0] ∨ v.1 = [0, 1] := by
  rcases v with ⟨u, hu⟩
  have hmem := (BGW.PlaneTree.mem_vertices_iff T₂.1 u).mpr hu
  rw [acceptance_dual_triangle] at hmem
  simp [plantTree, BGW.PlaneTree.plant, BGW.PlaneTree.vertices_node,
    BGW.PlaneTree.leaf] at hmem
  exact hmem

/-- The whole planted vertex space has diameter two, so the required threshold
at polygon size three is exactly `2 * ε`. -/
private theorem acceptance_triangle_plantedDiam : plantedDiam T₂ = 2 := by
  rw [plantedDiam]
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x _ y _
    rw [BGW.PlaneTree.dist_vertex_eq_graphDist]
    rcases acceptance_triangle_vertex_address x with hx | hx | hx | hx <;>
      rcases acceptance_triangle_vertex_address y with hy | hy | hy | hy <;>
      rw [hx, hy] <;> norm_num [BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]
  · have h := Metric.dist_le_diam_of_mem (isCompact_univ : IsCompact
      (Set.univ : Set T₂.1.Vertex)).isBounded
      (Set.mem_univ ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) 0).1)
      (Set.mem_univ ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) 1).1)
    rw [acceptance_triangle_leaf_dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂).injective.ne
        (by decide : (0 : Fin 3) ≠ 1))] at h
    exact h

private theorem acceptance_triangle_threshold (ε : ℝ) :
    diameterRandomThreshold ε 3 T₂ = 2 * ε := by
  rw [diameterRandomThreshold, acceptance_triangle_plantedDiam]
  have hs : Real.sqrt (3 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  rw [max_eq_left (by simpa using hs)]
  ring

private theorem acceptance_emptyTriangle_halfScale_good (ε : ℝ) (hε : 0 < ε) :
    letI := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
    clockwiseBoundaryDistortion hn₂ E₂ c½ = 0 ∧
      GromovHausdorff.ghDist (Fin 3) (ScaledMetric c½ (PlantedLeafPoint T₂)) = 0 ∧
      ¬diameterRandomThreshold ε 3 T₂ ≤
        GromovHausdorff.ghDist (Fin 3) (ScaledMetric c½ (PlantedLeafPoint T₂)) := by
  let _ := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
  have hdist : clockwiseBoundaryDistortion hn₂ E₂ c½ = 0 := by
    rw [acceptance_triangle_distortion]
    norm_num
  have hupper := ghDist_clockwiseDissection_le_boundaryDistortion hn₂ E₂ c½
  rw [hdist] at hupper
  have hgh : GromovHausdorff.ghDist (Fin 3) (ScaledMetric c½ (PlantedLeafPoint T₂)) = 0 :=
    le_antisymm (by simpa using hupper) dist_nonneg
  exact ⟨hdist, hgh, by rw [acceptance_triangle_threshold, hgh]; linarith⟩

private theorem acceptance_emptyTriangle_fairBinary (ε : ℝ) :
    letI := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
    clockwiseBoundaryDistortion hn₂ E₂ acceptance_triangle_fairScale = 1 / 3 ∧
      GromovHausdorff.ghDist (Fin 3)
        (ScaledMetric acceptance_triangle_fairScale (PlantedLeafPoint T₂)) = 1 / 6 ∧
      ((0 < ε ∧ diameterRandomThreshold ε 3 T₂ ≤
        GromovHausdorff.ghDist (Fin 3)
          (ScaledMetric acceptance_triangle_fairScale (PlantedLeafPoint T₂))) ↔
        (0 < ε ∧ ε ≤ 1 / 12)) := by
  let _ := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
  have hdist : clockwiseBoundaryDistortion hn₂ E₂ acceptance_triangle_fairScale = 1 / 3 := by
    rw [acceptance_triangle_distortion, acceptance_triangle_fairScale_val]
    norm_num
  have hupper := ghDist_clockwiseDissection_le_boundaryDistortion hn₂ E₂ acceptance_triangle_fairScale
  rw [hdist] at hupper
  have hlower := acceptance_triangle_gh_lower acceptance_triangle_fairScale
  rw [acceptance_triangle_fairScale_val] at hlower
  have hgh : GromovHausdorff.ghDist (Fin 3)
      (ScaledMetric acceptance_triangle_fairScale (PlantedLeafPoint T₂)) = 1 / 6 := by
    apply le_antisymm
    · linarith
    · norm_num at hlower
      linarith
  refine ⟨hdist, hgh, ?_⟩
  rw [acceptance_triangle_threshold, hgh]
  constructor <;> rintro ⟨hε, h⟩ <;> refine ⟨hε, ?_⟩ <;> linarith

end BGWTest.DissectionGaussianLimit
