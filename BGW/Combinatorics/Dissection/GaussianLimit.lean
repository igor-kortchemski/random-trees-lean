/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Combinatorics.Dissection.RandomThreshold
public import BGW.MetricMeasure.RootedUnderlyingGH
public import BGW.StableTrees.FiniteVarianceContour
import BGW.StableTrees.OffspringMean
import BGW.StableTrees.CriticalSupport
import all BGW.Combinatorics.Dissection.RandomThresholdAuxDenominator
import all BGW.Combinatorics.Dissection.GaussianLimitAuxGeometry
import all BGW.Combinatorics.Dissection.GaussianLimitAuxLeaf
/-!
# [CurienHaasKortchemski2015] dissection Gaussian limit

Source: [CurienHaasKortchemski2015], `thm:main`. The CRT scale is normalized to
the library excursion convention.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open scoped BigOperators ENNReal Topology
open BGW.LocallyFinite BGW.MetricMeasure
namespace BGW.Combinatorics.Dissection
/-- The Borel measurable-space structure on GH classes, kept local to this development. -/
noncomputable local instance ghMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace
local instance ghBorelSpace : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩
/-- The discrete measurable structure on the finite dissection carrier. -/
local instance clockwiseDissectionDiscreteMeasurableSpace (n : ℕ) : MeasurableSpace (ClockwiseDissection (n + 1)) := ⊤
/-- The positive scale `1 / sqrt N` used for an `N`-gon. -/
def polygonUnitScale (N : ℕ) (hN : 0 < N) : Set.Ioi (0 : ℝ) :=
  ⟨(Real.sqrt N)⁻¹, inv_pos.mpr (Real.sqrt_pos.2 (Nat.cast_pos.2 hN))⟩
/-- The source's tree scale `c_tree = 2 / (σ * sqrt μ₀)`. If `μ 0 = 0`, or the real variance
is zero (including a nonintegrable second moment), the denominator is zero and totalized division
returns zero. `leafConditionedTreeScale_pos` fences the intended positive regime. -/
noncomputable def leafConditionedTreeScale (μ : PMF ℕ) : ℝ :=
  2 / (Real.sqrt (variance (fun k : ℕ => (k : ℝ)) μ.toMeasure) * Real.sqrt (μ 0).toReal)
/-- Unfolding `leafConditionedTreeScale` gives the printed [CurienHaasKortchemski2015] coefficient. -/
theorem leafConditionedTreeScale_eq (μ : PMF ℕ) :
    leafConditionedTreeScale μ =
      2 / (Real.sqrt (variance (fun k : ℕ => (k : ℝ)) μ.toMeasure) *
        Real.sqrt (μ 0).toReal) := by
  rfl
/-- The tree scale is positive in the critical exponential-moment regime of
[CurienHaasKortchemski2015].
-/
theorem leafConditionedTreeScale_pos (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    0 < leafConditionedTreeScale μ := by
  have hc : BGW.StableTrees.IsCritical μ :=
    (BGW.StableTrees.isCritical_iff_offspringMean_eq_one μ).2 hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hsq := RandomThresholdAux.integrable_step_sq_of_exp μ hexp
  have hfin := BGW.StableTrees.Attraction.memLp_offspring_of_integrable_sq hsq
  have hsecond := BGW.StableTrees.Scalar.step_secondMoment_pos hc hne hfin
  rw [BGW.StableTrees.stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable] at hsecond
  have hvar : 0 < variance (fun k : ℕ => (k : ℝ)) μ.toMeasure := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
      BGW.StableTrees.Scalar.offspring_integral_eq_one hc]
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Function.comp_def] using hsecond
  have h0 : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  unfold leafConditionedTreeScale
  positivity
/-- The positively scaled GH class of a dissection in [CurienHaasKortchemski2015]. -/
noncomputable def clockwiseDissectionGH {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (c : Set.Ioi (0 : ℝ)) : GromovHausdorff.GHSpace :=
  letI := (ClockwiseDissection.graph_connected hn D).metricSpace
  GromovHausdorff.toGHSpace (ScaledMetric c (Fin (n + 1)))
/-- The positively scaled GH class of the root-aware planted leaf space of the dual tree. -/
noncomputable def plantedLeafSpaceGH {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (c : Set.Ioi (0 : ℝ)) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace
    (ScaledMetric c (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)))
/-- Pushforward of the [CurienHaasKortchemski2015] dissection law to scaled compact metric spaces.
-/
noncomputable def clockwiseDissectionGHLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c : Set.Ioi (0 : ℝ)) :
    ProbabilityMeasure GromovHausdorff.GHSpace :=
  ⟨((clockwiseDissectionPMF μ n h).map (fun D => clockwiseDissectionGH hn D c)).toMeasure,
    inferInstance⟩
/-- Pushforward of the same dissection law to scaled planted leaf trees. Using the same law
keeps the comparison on one probability space. -/
noncomputable def plantedLeafSpaceGHLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c : Set.Ioi (0 : ℝ)) :
    ProbabilityMeasure GromovHausdorff.GHSpace :=
  ⟨((clockwiseDissectionPMF μ n h).map (fun D => plantedLeafSpaceGH hn D c)).toMeasure,
    inferInstance⟩
/-- The GH law of `c · T_e`, encoded as the `c / 2` scaling of the library's `T_{2e}` law. -/
noncomputable def scaledCrtGHLaw (c : ℝ) (hc : 0 < c) :
    ProbabilityMeasure GromovHausdorff.GHSpace :=
  (BGW.ContinuumTrees.VervaatBridge.treeLaw.map
    (RootedMeasuredGHSpace.scale (c / 2) (div_pos hc (by norm_num)))).map
      BGW.ContinuumTrees.Coding.forgetToGH
/-- The CRT law is the pushforward of the Brownian excursion law under coding at scale `c`. -/
theorem scaledCrtGHLaw_eq_map (c : ℝ) (hc : 0 < c) :
    scaledCrtGHLaw c hc =
      BGW.ContinuumTrees.VervaatBridge.law.map (fun e =>
        BGW.ContinuumTrees.Coding.forgetToGH
          (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (c • e))) := by
  rw [scaledCrtGHLaw, BGW.ContinuumTrees.VervaatBridge.treeLaw_eq_map]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map BGW.ContinuumTrees.Coding.forgetToGH
    (Measure.map (RootedMeasuredGHSpace.scale (c / 2) (div_pos hc (by norm_num)))
      (Measure.map (fun e => BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace ((2 : ℝ) • e))
        BGW.ContinuumTrees.VervaatBridge.law)) = _
  rw [Measure.map_map BGW.ContinuumTrees.Coding.continuous_forgetToGH.measurable
    (RootedMeasuredGHSpace.measurable_scale _ _)]
  erw [Measure.map_map
    (BGW.ContinuumTrees.Coding.continuous_forgetToGH.comp
      (RootedMeasuredGHSpace.continuous_scale _ _)).measurable
      (BGW.ContinuumTrees.Coding.continuous_rootedMeasuredGHSpace.comp
        (continuous_id.const_smul (2 : ℝ))).measurable]
  congr 1
  funext e
  change BGW.ContinuumTrees.Coding.forgetToGH
    (RootedMeasuredGHSpace.scale (c / 2) (div_pos hc (by norm_num))
      (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace ((2 : ℝ) • e))) = _
  rw [BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace_smul, smul_smul]
  congr 4
  ring
/-- Along admissible polygon sizes, the planted leaf tree normalized by `1 / sqrt (n + 1)`
converges to `c_tree · T_e`. This is the first GH input to the main theorem of
[CurienHaasKortchemski2015]. -/
theorem plantedLeafSpaceGHLaw_tendsto (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    Tendsto (fun k => plantedLeafSpaceGHLaw μ (hq k) (hμq k)
      (polygonUnitScale (q k + 1) (Nat.succ_pos _))) atTop
      (𝓝 (scaledCrtGHLaw (leafConditionedTreeScale μ) (leafConditionedTreeScale_pos μ hmean hμ1 hexp))) := by
  let b : ℕ → ℝ := fun k =>
    BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2 q
      (fun k => BGW.StableTrees.Attraction.norming (BGW.StableTrees.stepLaw μ) 2 (q k)) k
  let c : Set.Ioi (0 : ℝ) :=
    ⟨leafConditionedTreeScale μ / Real.sqrt 2, div_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
      (Real.sqrt_pos.2 (by norm_num))⟩
  have hc : 0 < leafConditionedTreeScale μ := leafConditionedTreeScale_pos μ hmean hμ1 hexp
  have hbpos (k : ℕ) : 0 < b k := by
    have h : 0 < (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k : ℝ) :=
      (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k).2
    apply inv_pos.mp
    simpa only [b, GaussianLimitAux.leafContourScale] using h
  let r : ℕ → Set.Ioi (0 : ℝ) := fun k =>
    ⟨b k / Real.sqrt (q k + 1), div_pos (hbpos k)
      (Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos (q k)))⟩
  have hr : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 (c : ℝ)) := by
    obtain ⟨_, _, hscale, _⟩ := GaussianLimitAux.leafScalar_asymptotics
      μ hmean hμ1 hexp hqtop hq
    dsimp only [r, c, b, leafConditionedTreeScale]
    rw [← GaussianLimitAux.variance_stepLaw_offspring μ hmean]
    simpa only [div_eq_mul_inv, one_div, one_mul] using hscale
  let L : ProbabilityMeasure GromovHausdorff.GHSpace :=
    (((BGW.ContinuumTrees.VervaatBridge.law.map (fun e => Real.sqrt 2 • e)).map
      BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace).map
        BGW.ContinuumTrees.Coding.forgetToGH)
  have hbase : Tendsto (fun k => (GaussianLimitAux.dissectionProbability μ (hμq k)).map
      (fun D => GaussianLimitAux.leafGH (hq k) D
        (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k))) atTop (𝓝 L) :=
    GaussianLimitAux.leafTree_gh_tendsto_aux μ hmean hμ1 hexp hqtop hq hμq
  have herr : ∀ ε > 0, Tendsto (fun k =>
      (GaussianLimitAux.dissectionProbability μ (hμq k) :
        Measure (ClockwiseDissection (q k + 1))).real
        {D : ClockwiseDissection (q k + 1) | ε < dist (r k) c}) atTop (𝓝 0) := by
    intro ε hε
    have he : ∀ᶠ k in atTop, {D : ClockwiseDissection (q k + 1) | ε < dist (r k) c} = ∅ := by
      filter_upwards [(Metric.tendsto_nhds.mp hr) ε hε] with k hk
      exact Set.eq_empty_iff_forall_notMem.mpr fun D hD => not_lt_of_ge hk.le hD
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    simp [hk]
  have hpair := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
    (fun k => GaussianLimitAux.dissectionProbability μ (hμq k))
    (fun k => measurable_of_countable _) (fun k => measurable_const) hbase herr
  let Φ : GromovHausdorff.GHSpace × Set.Ioi (0 : ℝ) → GromovHausdorff.GHSpace :=
    fun z => GaussianLimitAux.ghScale z.2 z.1
  have hΦ : Continuous Φ :=
    GaussianLimitAux.continuous_ghScale_joint.comp continuous_swap
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpair hΦ
  have hseq (k : ℕ) : plantedLeafSpaceGHLaw μ (hq k) (hμq k)
      (polygonUnitScale (q k + 1) (Nat.succ_pos _)) =
      ((GaussianLimitAux.dissectionProbability μ (hμq k)).map (fun D =>
        (GaussianLimitAux.leafGH (hq k) D
          (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k), r k))).map Φ := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((clockwiseDissectionPMF μ (q k) (hμq k)).map (fun D =>
      plantedLeafSpaceGH (hq k) D (polygonUnitScale (q k + 1) (Nat.succ_pos _)))).toMeasure =
      Measure.map Φ (Measure.map (fun D =>
        (GaussianLimitAux.leafGH (hq k) D
          (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k), r k))
        (clockwiseDissectionPMF μ (q k) (hμq k)).toMeasure)
    rw [Measure.map_map hΦ.measurable ((measurable_of_countable _).prodMk measurable_const)]
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _)]
    congr 1
    funext D
    change plantedLeafSpaceGH (hq k) D (polygonUnitScale (q k + 1) (Nat.succ_pos _)) =
      GaussianLimitAux.ghScale (r k) (GaussianLimitAux.leafGH (hq k) D
        (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k))
    rw [plantedLeafSpaceGH, GaussianLimitAux.leafGH, GaussianLimitAux.ghScale_toGHSpace,
      GaussianLimitAux.toGHSpace_scaledMetric_mul]
    have he : (⟨(r k : ℝ) *
        (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k : ℝ),
        mul_pos (r k).2
          (GaussianLimitAux.leafContourScale μ hmean hμ1 hexp hq k).2⟩ : Set.Ioi (0 : ℝ)) =
        polygonUnitScale (q k + 1) (Nat.succ_pos _) := by
      apply Subtype.ext
      dsimp [r, GaussianLimitAux.leafContourScale, b, polygonUnitScale]
      norm_num only [Nat.cast_add, Nat.cast_one]
      field_simp [(hbpos k).ne',
        (Real.sqrt_pos.2 (show (0 : ℝ) < q k + 1 by positivity)).ne']
      exact div_self (hbpos k).ne'
    rw [he]
  have htarget : (L.map (fun X => (X, c))).map Φ =
      scaledCrtGHLaw (leafConditionedTreeScale μ) (leafConditionedTreeScale_pos μ hmean hμ1 hexp) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [scaledCrtGHLaw_eq_map]
    change Measure.map Φ (Measure.map (fun X => (X, c)) (Measure.map
      BGW.ContinuumTrees.Coding.forgetToGH (Measure.map
        BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace
          (Measure.map (fun e => Real.sqrt 2 • e)
            BGW.ContinuumTrees.VervaatBridge.law)))) =
      Measure.map (fun e => BGW.ContinuumTrees.Coding.forgetToGH
        (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (leafConditionedTreeScale μ • e)))
        BGW.ContinuumTrees.VervaatBridge.law
    have hpre : Measurable
        ((Φ ∘ fun X : GromovHausdorff.GHSpace => (X, c)) ∘
          BGW.ContinuumTrees.Coding.forgetToGH) :=
      (hΦ.measurable.comp (continuous_id.prodMk continuous_const).measurable).comp
        BGW.ContinuumTrees.Coding.continuous_forgetToGH.measurable
    have hcomp : Measurable
        (((Φ ∘ fun X : GromovHausdorff.GHSpace => (X, c)) ∘
          BGW.ContinuumTrees.Coding.forgetToGH) ∘
          BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace) :=
      hpre.comp BGW.ContinuumTrees.Coding.continuous_rootedMeasuredGHSpace.measurable
    erw [Measure.map_map hΦ.measurable (continuous_id.prodMk continuous_const).measurable]
    rw [Measure.map_map (hΦ.measurable.comp (continuous_id.prodMk continuous_const).measurable)
      BGW.ContinuumTrees.Coding.continuous_forgetToGH.measurable]
    erw [Measure.map_map hpre BGW.ContinuumTrees.Coding.continuous_rootedMeasuredGHSpace.measurable]
    erw [Measure.map_map hcomp (continuous_id.const_smul (Real.sqrt 2)).measurable]
    apply Measure.map_congr
    filter_upwards [] with e
    change GaussianLimitAux.ghScale c (BGW.ContinuumTrees.Coding.forgetToGH
      (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (Real.sqrt 2 • e))) = _
    rw [GaussianLimitAux.ghScale_forgetToGH]
    have hcpos : 0 < (c : ℝ) := c.2
    erw [BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace_smul
      (Real.sqrt 2 • e) (c : ℝ) hcpos]
    rw [smul_smul]
    have hscalar : (c : ℝ) * Real.sqrt 2 = leafConditionedTreeScale μ := by
      dsimp [c]
      field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hscalar]
  rw [htarget] at hmap
  exact hmap.congr' (Filter.Eventually.of_forall fun k => (hseq k).symm)
private theorem ghScale_scaledCrtGHLaw (a : Set.Ioi (0 : ℝ)) (c : ℝ) (hc : 0 < c) :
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
private theorem dist_clockwiseDissection_ghScale_leaf {n : ℕ} (hn : 2 ≤ n)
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
private theorem dist_clockwiseDissection_ghScale_leaf_le {n : ℕ} (hn : 2 ≤ n)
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
  rw [dist_clockwiseDissection_ghScale_leaf]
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
private theorem clockwiseDissection_gh_error_subset (μ : PMF ℕ)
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
  have hdist := dist_clockwiseDissection_ghScale_leaf_le (hq k) D cgeo hδ hM hM1 hdiam hsupD
  exact not_lt_of_ge (hdist.trans_lt (half_lt_self hδ)).le hD
private theorem measureReal_bad_lt_of_subset_union {Ω : Type*} [MeasurableSpace Ω]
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
private theorem clockwiseDissection_gh_error (μ : PMF ℕ)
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
    exact clockwiseDissection_gh_error_subset μ hmean hμ1 hexp hq k (b := b) (r := r)
      (c0 := c0) (δ := δ) (M := M) (K := K) (hbpos k) hδ hM hM1 hK hrk hbr hKM0 rfl
  have ht : (GaussianLimitAux.dissectionProbability μ (hμq k) :
      Measure (ClockwiseDissection (q k + 1))).real T < η / 4 := by
    simpa only [T] using htail k
  have hs : (GaussianLimitAux.dissectionProbability μ (hμq k) :
      Measure (ClockwiseDissection (q k + 1))).real S ≤
      C * Real.exp (-c * ((q k + 1 : ℕ) : ℝ) ^ a) := by
    rw [houter S]
    simpa only [ε0] using hsup
  exact measureReal_bad_lt_of_subset_union _ _ S T _ η hη hsub hs ht hk
/-- [CurienHaasKortchemski2015] `thm:main`: the Gaussian GH limit of a normalized Boltzmann
dissection. -/
theorem clockwiseDissection_gh_tendsto (μ : PMF ℕ)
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
  rw [ghScale_scaledCrtGHLaw] at hGlim0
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
    (clockwiseDissection_gh_error μ hmean hμ1 hexp hqtop hq hμq) hGlim).congr'
    (Filter.Eventually.of_forall hFlaw)
end BGW.Combinatorics.Dissection
