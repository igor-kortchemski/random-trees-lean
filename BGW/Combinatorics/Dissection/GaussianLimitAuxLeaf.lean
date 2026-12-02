/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Rerooting
public import BGW.Combinatorics.Dissection.DualTree
import all BGW.Combinatorics.Dissection.GaussianLimitAuxGeometry
import BGW.ContinuumTrees.ContourPaperTransfer
import BGW.StableTrees.FiniteVarianceContour
import all BGW.Combinatorics.Dissection.RandomThresholdAuxDenominator
import BGW.StableTrees.LeafConditioning.LeafLimits.Amplitude
import all BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ContourHeightLattice
import all BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.FullBridgeLattice
import all BGW.StableTrees.LeafConditioning.ClassicalLimits.Perturbation
import BGW.StableTrees.OffspringMean
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import BGW.MetricMeasure.RootedUnderlyingGH
public import BGW.MetricMeasure.RootedScaling
import BGW.StableTrees.CriticalSupport

/-!
# Private deterministic contour transfer for leaf-conditioned trees

The finite-variance leaf-conditioned contour theorem has random tree-size amplitude. Size
concentration and norming ratios replace it by the deterministic Remark 5.10 amplitude, without
aperiodicity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
open BGW.LocallyFinite BGW.MetricMeasure

namespace BGW.Combinatorics.Dissection.GaussianLimitAux

private noncomputable local instance ghMeasurableSpaceLeaf :
    MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace

private local instance ghBorelSpaceLeaf : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩




private noncomputable local instance leafApproximationDissectionDiscreteMeasurableSpace (n : ℕ) :
    MeasurableSpace (ClockwiseDissection (n + 1)) := ⊤

private noncomputable def fullTreeGHLaw {n : ℕ} (μ : PMF ℕ) (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c : Set.Ioi (0 : ℝ)) :
    ProbabilityMeasure GromovHausdorff.GHSpace :=
  ⟨((clockwiseDissectionPMF μ n h).map (fun D => GromovHausdorff.toGHSpace
    (ScaledMetric c (clockwiseSuccessorDualTree hn D).mirror.Vertex))).toMeasure, inferInstance⟩

open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ContourHeightLattice
open BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.FullBridgeLattice


private theorem codingTripleAt_eq_paper {p : ℝ} (hp : 0 < p) (B : ℕ → ℝ) (n : ℕ)
    (hB : 0 < B n) {τ : LocallyFinite.Tree} (hfin : FiniteVertices τ) :
    (codingTripleAt p 2 B n τ).2.1 =
      (BGW.ContinuumTrees.FiniteTree.remarkDivisor p 2 (fun _ : ℕ => n) B n)⁻¹ •
        (toPlaneTree τ).paperContourFunction := by
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hfin
  apply ContinuousMap.ext
  intro s
  rw [toPlaneTree_toLocallyFinite]
  change (p ^ (1 - 1 / (2 : ℝ)) * B n / n) *
      ExactContour.treeContourLin t.toLocallyFinite
        (2 * (treeSize t.toLocallyFinite : ℝ) * (s : ℝ)) =
    (BGW.ContinuumTrees.FiniteTree.remarkDivisor p 2 (fun _ : ℕ => n) B n)⁻¹ *
      t.paperContourFunction s
  rw [treeSize_toLocallyFinite, ExactContour.treeContourLin_toLocallyFinite,
    ← BGW.PlaneTree.paperContourFunction_eq_contourLin]
  congr 1
  have hp' : p ^ (1 / (2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hcoef : p ^ (1 - 1 / (2 : ℝ)) * B n / n =
      (BGW.ContinuumTrees.FiniteTree.remarkDivisor p 2 (fun _ : ℕ => n) B n)⁻¹ := by
    have htwo : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
    rw [htwo]
    dsimp [BGW.ContinuumTrees.FiniteTree.remarkDivisor]
    field_simp [hp', hB.ne']
    ring_nf
  exact hcoef

private theorem leaf_deterministic_contour (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    let B := norming (stepLaw μ) 2
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      (codingTripleAt (μ 0).toReal 2 B (q k) τ).2.1)) atTop
      (𝓝 ((excLaw 2).map Prod.snd)) := by
  have hc : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).2 hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  have hsq := RandomThresholdAux.integrable_step_sq_of_exp μ hexp
  have hfin := memLp_offspring_of_integrable_sq hsq
  have hdom : StableDomain μ 2 (norming (stepLaw μ) 2) :=
    stableDomain_norming_finiteVariance hc hne hfin
  have hDA : ∃ a, StableDomain μ 2 a := ⟨_, hdom⟩
  let B := norming (stepLaw μ) 2
  have hB : IsRealStableAttracted (realOffspringStepLaw μ) 2 B :=
    Coding.Norming.isRealStableAttracted_norming hc hne hDA
  have hq (k : ℕ) : LeafAdmissible μ (q k) := by
    have hpos : 0 < leafOnlyNormalizer μ (q k) := by
      apply (leafOnlyNormalizer_pos_iff_dissection μ (hc.apply_zero_ne_zero hne)
        (hq k)).2
      rw [← clockwiseDissectionNormalizer_eq]
      exact hμq k
    change bienaymeLaw μ.toMeasure (LocallyFinite.leafCountEvent (q k)) ≠ 0
    rw [bienaymeLaw_leafCountEvent μ hμ1]
    exact hpos.ne'
  dsimp only
  let P : ℕ → ProbabilityMeasure LocallyFinite.Tree := fun k => leafTreeLaw μ (q k)
  let r : ℕ → ℕ := fun k => ⌊(q k : ℝ) / (μ 0).toReal⌋₊
  have hrtop : Tendsto r atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hqtop).atTop_div_const hp)
  have hr : Tendsto (fun k => (r k : ℝ) / q k) atTop (𝓝 (1 / (μ 0).toReal)) := by
    simpa only [r, Function.comp_def, one_div_mul_eq_div] using
      ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (μ 0).toReal)
        (one_div_pos.mpr hp).le).comp tendsto_natCast_atTop_atTop).comp hqtop
  have hsize : ErrorConverges P (fun k τ => (treeSize τ : ℝ) / q k)
      (1 / (μ 0).toReal) := by
    intro ε hε
    simpa only [P, Real.dist_eq] using
      _root_.BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf
        hc hne hDA hqtop hq hε
  have hratio := probability_index_ratio P hqtop (one_div_pos.mpr hp) hr hsize
  have hBN := probability_norming_ratio P hB hrtop hratio
  have hA := hB.tendsto_norming_ratio (one_div_pos.mpr hp) hqtop hr
  have hAp : (1 / (μ 0).toReal) ^ (1 / (2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (one_div_pos.mpr hp) _).ne'
  have hAi := probability_continuous P (probability_const P hA)
    (G := fun x : ℝ => x⁻¹) (continuousAt_id.inv₀ hAp)
  have hBNi := probability_continuous P hBN (G := fun x : ℝ => x⁻¹)
    (continuousAt_id.inv₀ one_ne_zero)
  simp only [inv_one] at hBNi
  have hp12 := probability_continuous_pair P (G := fun z : ℝ × ℝ => z.1 * z.2)
    hAi hBNi (continuous_fst.mul continuous_snd).continuousAt
  have hleft := probability_continuous_pair P (G := fun z : ℝ × ℝ => z.1 * z.2)
    (probability_const P (tendsto_const_nhds (x := (μ 0).toReal ^ (1 / (2 : ℝ)))))
    hp12 (continuous_fst.mul continuous_snd).continuousAt
  have hprod := probability_continuous_pair P (G := fun z : ℝ × ℝ => z.1 * z.2)
    hleft hsize (continuous_fst.mul continuous_snd).continuousAt
  have hAval : (1 / (μ 0).toReal) ^ (1 / (2 : ℝ)) =
      (Real.sqrt ((μ 0).toReal))⁻¹ := by
    rw [Real.div_rpow (by positivity) hp.le, Real.one_rpow, ← Real.sqrt_eq_rpow, one_div]
  have hval : (μ 0).toReal ^ (1 / (2 : ℝ)) *
      (((1 / (μ 0).toReal) ^ (1 / (2 : ℝ)))⁻¹ * 1) * (1 / (μ 0).toReal) = 1 := by
    rw [hAval, ← Real.sqrt_eq_rpow, inv_inv, mul_one]
    field_simp [(Real.sqrt_pos.2 hp).ne', hp.ne']
    nlinarith [Real.sq_sqrt hp.le]
  rw [hval] at hprod
  let K : ℕ → LocallyFinite.Tree → ℝ := fun k τ =>
    (μ 0).toReal ^ (1 / (2 : ℝ)) *
      ((B (r k) / B (q k))⁻¹ * (B (treeSize τ) / B (r k))⁻¹) * ((treeSize τ : ℝ) / q k)
  have hK : ∀ ε > 0, Tendsto (fun k => (P k : Measure LocallyFinite.Tree).real
      {τ | ε < dist (K k τ) 1}) atTop (𝓝 0) := by
    intro ε hε
    exact hprod ε hε
  let Z : ℕ → LocallyFinite.Tree → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun _ τ => (codingTriple B τ).2.1
  have hZm : ∀ k, Measurable (Z k) := fun _ => (measurable_codingTriple B).snd.fst
  have hKmeas : ∀ k, Measurable (K k) := by
    intro k
    have hBz : Measurable (fun τ : LocallyFinite.Tree => B (treeSize τ)) :=
      (measurable_from_nat (f := B)).comp measurable_treeSize
    apply Measurable.mul
    · apply Measurable.mul measurable_const
      apply Measurable.mul
      · exact measurable_const
      · exact (hBz.div measurable_const).inv
    · exact ((measurable_from_nat (f := fun z : ℕ => (z : ℝ))).comp
      measurable_treeSize).div measurable_const
  let S : ℕ → LocallyFinite.Tree → Set.Ioi (0 : ℝ) := fun _ _ => ⟨1, one_pos⟩
  have hSm : ∀ k, Measurable (fun τ => ((S k τ : ℝ))) := fun _ => measurable_const
  have hS : ∀ ε > 0, Tendsto (fun k => (P k : Measure LocallyFinite.Tree).real
      {τ | ε < dist ((S k τ : ℝ)) 1}) atTop (𝓝 0) := by
    intro ε hε
    exact probability_const P tendsto_const_nhds ε hε
  have ht := tendsto_leafTreeLaw_contourHeight hc hne hB hqtop hq
  have hZ : Tendsto (fun k => (P k).map (Z k)) atTop
      (𝓝 ((excLaw 2).map Prod.snd)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
    have hlim : ((excLaw 2).map (fun p => (p.2, p.2))).map Prod.fst =
        (excLaw 2).map Prod.snd := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map Prod.fst (Measure.map
      (fun p : BGW.Skorokhod.D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) => (p.2, p.2))
      (excLaw 2).toMeasure) = _
      rw [Measure.map_map measurable_fst (measurable_snd.prodMk measurable_snd)]
      rfl
    have hseq (k : ℕ) : (P k).map (Z k) =
        ((leafTreeLaw μ (q k)).map (fun τ => (codingTriple B τ).2)).map Prod.fst := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (Z k) (leafTreeLaw μ (q k)).toMeasure =
        Measure.map Prod.fst (Measure.map (fun τ => (codingTriple B τ).2)
          (leafTreeLaw μ (q k)).toMeasure)
      rw [Measure.map_map measurable_fst (measurable_codingTriple B).snd]
      rfl
    simpa only [hlim] using h.congr (fun k => (hseq k).symm)
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) × ℝ × Set.Ioi (0 : ℝ) →
      C(Set.Icc (0 : ℝ) 1, ℝ) := fun z => ((z.2.1 : ℝ) • z.1)
  have hF : Measurable F := (continuous_snd.fst.smul continuous_fst).measurable
  have hcont : ∀ᵐ e : C(Set.Icc (0 : ℝ) 1, ℝ) ∂((excLaw 2).map Prod.snd).toMeasure,
      ContinuousAt F (e, 1, ⟨1, one_pos⟩) :=
    Filter.Eventually.of_forall fun _ => (continuous_snd.fst.smul continuous_fst).continuousAt
  have hm := BGW.StableTrees.LeafConditioning.ClassicalLimits.Perturbation.perturb_mapping
    P Z K S hZm hKmeas hSm
    ((excLaw 2).map Prod.snd) 1 hZ hK hS F hF hcont
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
  have heq : ∀ᶠ k in atTop,
      (fun τ => F (Z k τ, K k τ, S k τ)) =ᵐ[(P k : Measure LocallyFinite.Tree)]
        (fun τ => (codingTripleAt (μ 0).toReal 2 B (q k) τ).2.1) := by
    filter_upwards [hqtop.eventually_ge_atTop (max N 2),
      hrtop.eventually_ge_atTop N] with k hkq hkr
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hq k)] with τ hτ
    have hkq2 : 2 ≤ q k := (le_max_right _ _).trans hkq
    have hkN : N ≤ q k := (le_max_left _ _).trans hkq
    have hkq0 : (q k : ℝ) ≠ 0 := by exact_mod_cast (by omega : q k ≠ 0)
    have hqB : B (q k) ≠ 0 := (hN _ hkN).ne'
    have hrB : B (r k) ≠ 0 := (hN _ hkr).ne'
    have hz : treeSize τ ≠ 0 := by omega
    have hzR : (treeSize τ : ℝ) ≠ 0 := by exact_mod_cast hz
    have hzB : B (treeSize τ) ≠ 0 := (hN _ (hkN.trans hτ.2)).ne'
    apply ContinuousMap.ext
    intro s
    change (K k τ : ℝ) * (B (treeSize τ) / (treeSize τ : ℝ) *
      ExactContour.treeContourLin τ (2 * (treeSize τ : ℝ) * (s : ℝ))) =
      ((μ 0).toReal ^ (1 - 1 / (2 : ℝ)) * B (q k) / q k) *
        ExactContour.treeContourLin τ (2 * (treeSize τ : ℝ) * (s : ℝ))
    have htwo : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
    rw [htwo]
    dsimp only [K]
    field_simp [hkq0, hqB, hrB, hzR, hzB]
  have heqMaps : (fun k => (P k).map (fun τ => F (Z k τ, K k τ, S k τ))) =ᶠ[atTop]
      (fun k => (P k).map (fun τ => (codingTripleAt (μ 0).toReal 2 B (q k) τ).2.1)) :=
    heq.mono fun k hk => ProbabilityMeasure.toMeasure_injective (Measure.map_congr hk)
  have hm' := hm.congr' heqMaps
  have hlim : ((excLaw 2).map Prod.snd).map (fun e => F (e, 1, ⟨1, one_pos⟩)) =
      (excLaw 2).map Prod.snd := by
    apply ProbabilityMeasure.toMeasure_injective
    have hfun : (fun e => F (e, 1, ⟨1, one_pos⟩)) = id := by
      funext e
      apply ContinuousMap.ext
      intro s
      change 1 * e s = e s
      rw [one_mul]
    change Measure.map (fun e => F (e, 1, ⟨1, one_pos⟩))
      ((excLaw 2).map Prod.snd).toMeasure = (excLaw 2).map Prod.snd
    rw [hfun, Measure.map_id]
  rw [hlim] at hm'
  exact hm'


private theorem leaf_norming_pos (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {n : ℕ} (hn : 2 ≤ n) : 0 < norming (stepLaw μ) 2 n := by
  have hc : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).2 hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hdom := stableDomain_norming_finiteVariance hc hne
    (memLp_offspring_of_integrable_sq (RandomThresholdAux.integrable_step_sq_of_exp μ hexp))
  exact hdom.pos n (by omega)


private noncomputable def leafContourScale (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hq : ∀ k, 2 ≤ q k) (k : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨(BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2 q
      (fun k => norming (stepLaw μ) 2 (q k)) k)⁻¹,
    inv_pos.mpr (BGW.ContinuumTrees.FiniteTree.remarkDivisor_pos (θ := 2)
      (ENNReal.toReal_pos ((isCritical_iff_offspringMean_eq_one μ).2 hmean |>.apply_zero_ne_zero
        (by simp [hμ1])) (μ.apply_ne_top 0))
      (fun k => lt_of_lt_of_le (by norm_num) (hq k))
      (fun k => leaf_norming_pos μ hmean hμ1 hexp (hq k)) k)⟩



private theorem variance_stepLaw_offspring (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) :
    BGW.Probability.RandomWalk.variance (stepLaw μ) =
      variance (fun k : ℕ => (k : ℝ)) μ.toMeasure := by
  have hc : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).2 hmean
  rw [BGW.Probability.RandomWalk.variance, mean_stepLaw hc,
    variance_eq_integral (measurable_of_countable _).aemeasurable,
    Scalar.offspring_integral_eq_one hc]
  simp only [sub_zero]
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]

private theorem leafScalar_asymptotics (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k) :
    let B := norming (stepLaw μ) 2
    let b : ℕ → ℝ := fun k =>
      BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2 q (fun k => B (q k)) k
    Tendsto b atTop atTop ∧
      Tendsto (fun k => B (q k) / (q k : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k => b k / Real.sqrt (q k + 1)) atTop
        (𝓝 ((2 / (Real.sqrt (BGW.Probability.RandomWalk.variance (stepLaw μ)) *
          Real.sqrt (μ 0).toReal)) * (1 / Real.sqrt 2))) ∧
      Tendsto (fun k => (b k)⁻¹ * (1 + Real.log (q k + 1) / Real.log 2)) atTop
        (𝓝 0) := by
  dsimp only
  have hc : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).2 hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hsq := RandomThresholdAux.integrable_step_sq_of_exp μ hexp
  have hfin := memLp_offspring_of_integrable_sq hsq
  have hdom : StableDomain μ 2 (norming (stepLaw μ) 2) :=
    stableDomain_norming_finiteVariance hc hne hfin
  have hsqi := (Scalar.memLp_step_of_memLp_offspring hfin).integrable_sq
  have hσ : 0 < BGW.Probability.RandomWalk.variance (stepLaw μ) :=
    DomainCriterion.variance_pos_of_integrable_sq (stableDomain_isStableAttracted hdom)
      (integrable_stepLaw hc) hsqi
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  let B := norming (stepLaw μ) 2
  let b : ℕ → ℝ := fun k =>
    BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2 q (fun k => B (q k)) k
  let C : ℝ := 2 / (Real.sqrt (BGW.Probability.RandomWalk.variance (stepLaw μ)) *
    Real.sqrt (μ 0).toReal)
  have hC : 0 < C := div_pos (by norm_num) (mul_pos (Real.sqrt_pos.2 hσ) (Real.sqrt_pos.2 hp))
  have htwo : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
  have hform (k : ℕ) (hk : 0 < q k) : b k = C * Real.sqrt ((q k : ℝ) / 2) := by
    dsimp [b, B, C, BGW.ContinuumTrees.FiniteTree.remarkDivisor]
    rw [htwo, norming_of_integrable_sq hsqi, ← Real.sqrt_eq_rpow, Real.sqrt_div]
    field_simp [hp.ne', hσ.ne', hk.ne', (Real.sqrt_pos.2 hσ).ne', (Real.sqrt_pos.2 hp).ne']
    all_goals nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (q k : ℝ) by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs : Tendsto (fun k => Real.sqrt ((q k : ℝ) / 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hqtop).atTop_div_const (by norm_num))
  have hb : Tendsto b atTop atTop := by
    apply (Tendsto.const_mul_atTop hC hs).congr'
    filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
    exact (hform k (by exact_mod_cast hk)).symm
  have hNB : Tendsto (fun k => B (q k) / (q k : ℝ)) atTop (𝓝 0) := by
    have hroot : Tendsto (fun k => Real.sqrt (2 * (q k : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp hqtop))
    have hz : Tendsto (fun k => Real.sqrt (BGW.Probability.RandomWalk.variance (stepLaw μ)) *
        (Real.sqrt (2 * (q k : ℝ)))⁻¹) atTop
        (𝓝 (Real.sqrt (BGW.Probability.RandomWalk.variance (stepLaw μ)) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hroot)
    rw [mul_zero] at hz
    apply hz.congr'
    filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
    change _ = norming (stepLaw μ) 2 (q k) / (q k : ℝ)
    rw [norming_of_integrable_sq hsqi]
    have hqpos : (0 : ℝ) < q k := by exact_mod_cast hk
    have hhalf : Real.sqrt (2 * (q k : ℝ)) = 2 * Real.sqrt ((q k : ℝ) / 2) := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (q k : ℝ) / 2)]
      ring
    have hs4 : Real.sqrt 4 = 2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      norm_num
    rw [hhalf]
    field_simp [hs4, hqpos.ne', (Real.sqrt_pos.2 hσ).ne',
      (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (q k : ℝ) / 2)).ne']
    all_goals nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (q k : ℝ) / 2 by positivity)]
  have hqpos (k : ℕ) : (0 : ℝ) < q k := by have := hq k; positivity
  have hfrac : Tendsto (fun k => (q k : ℝ) / ((q k : ℝ) + 1)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun k => (q k : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_one] using
        tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hqtop)
    have hi := tendsto_inv_atTop_zero.comp hadd
    have hbase : Tendsto (fun k => 1 - ((q k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hi
    apply hbase.congr'
    filter_upwards with k
    field_simp [(by positivity : ((q k : ℝ) + 1) ≠ 0)]
    ring
  have hmul : Tendsto (fun k => b k / Real.sqrt (q k + 1)) atTop
      (𝓝 (C * (1 / Real.sqrt 2))) := by
    have hfrac' : Tendsto (fun k => Real.sqrt ((q k : ℝ) / 2) /
        Real.sqrt (q k + 1)) atTop (𝓝 (1 / Real.sqrt 2)) := by
      have harg : Tendsto (fun k => (q k : ℝ) / (2 * ((q k : ℝ) + 1))) atTop
          (𝓝 (1 / 2)) := (hfrac.div_const 2).congr' (by
        filter_upwards with k
        rw [div_div]
        ring)
      have h1 : Tendsto (fun k => Real.sqrt ((q k : ℝ) / (2 * ((q k : ℝ) + 1)))) atTop
          (𝓝 (Real.sqrt (1 / 2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp harg
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv] at h1
      have heq (k : ℕ) : Real.sqrt ((q k : ℝ) / 2) / Real.sqrt (q k + 1) =
          Real.sqrt ((q k : ℝ) / (2 * ((q k : ℝ) + 1))) := by
        rw [← Real.sqrt_div, div_div, mul_comm]; positivity
      simpa only [one_div] using h1.congr (fun k => (heq k).symm)
    have hp' := hfrac'.const_mul C
    apply hp'.congr'
    filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
    rw [hform k (by exact_mod_cast hk)]
    ring
  refine ⟨hb, hNB, hmul, ?_⟩
  have hL : Tendsto (fun k => Real.log (q k) / Real.sqrt ((q k : ℝ) / 2)) atTop (𝓝 0) := by
    have hl : Tendsto (fun k => Real.log (q k) / (q k : ℝ) ^ (1 / (2 : ℝ))) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp hqtop)
    have hl' : Tendsto (fun k => Real.sqrt 2 *
        (Real.log (q k) / (q k : ℝ) ^ (1 / (2 : ℝ)))) atTop (𝓝 0) := by
      simpa using hl.const_mul (Real.sqrt 2)
    apply hl'.congr'
    filter_upwards with k
    rw [Real.sqrt_div, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne', (hqpos k).ne']
    all_goals positivity
  let U : ℕ → ℝ := fun k => C⁻¹ * (Real.sqrt ((q k : ℝ) / 2))⁻¹ +
    (2 * C⁻¹ / Real.log 2) * (Real.log (q k) / Real.sqrt ((q k : ℝ) / 2))
  have hU : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => C⁻¹ * (Real.sqrt ((q k : ℝ) / 2))⁻¹) atTop (𝓝 0) := by
      have hi : Tendsto (fun k => C⁻¹ * (Real.sqrt ((q k : ℝ) / 2))⁻¹) atTop
          (𝓝 (C⁻¹ * 0)) := tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hs)
      have hi' := hi
      simpa only [mul_zero] using hi'
    have h2 : Tendsto (fun k => (2 * C⁻¹ / Real.log 2) *
        (Real.log (q k) / Real.sqrt ((q k : ℝ) / 2))) atTop (𝓝 0) := by
      have hi : Tendsto (fun k => (Real.log (q k) / Real.sqrt ((q k : ℝ) / 2)) *
        (2 * C⁻¹ / Real.log 2)) atTop (𝓝 (0 * (2 * C⁻¹ / Real.log 2))) :=
        hL.mul_const (2 * C⁻¹ / Real.log 2)
      simpa only [mul_comm, zero_mul] using hi
    simpa only [U, zero_add] using h1.add h2
  have hb0 (k : ℕ) : 0 ≤ b k := by
    rw [hform k (by have := hq k; omega)]
    exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hlognonneg (k : ℕ) : 0 ≤ 1 + Real.log (q k + 1) / Real.log 2 := by
    have hq2 : (2 : ℝ) ≤ q k := by exact_mod_cast hq k
    have hnon : 0 ≤ Real.log (q k + 1) := Real.log_nonneg (by linarith)
    positivity
  apply squeeze_zero' (Filter.Eventually.of_forall fun k =>
    mul_nonneg (inv_nonneg.mpr (hb0 k)) (hlognonneg k)) ?_ hU
  filter_upwards [hqtop.eventually_ge_atTop 2] with k hk
  have hpq : 0 < q k := by omega
  have hlog : Real.log ((q k : ℝ) + 1) ≤ 2 * Real.log (q k) := by
    have hle : (q k : ℝ) + 1 ≤ (q k : ℝ) ^ 2 := by
      have hk' : (2 : ℝ) ≤ q k := by exact_mod_cast hk
      nlinarith [sq_nonneg ((q k : ℝ) - 2)]
    calc
      _ ≤ Real.log ((q k : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (q k) := by rw [Real.log_pow]; norm_num
  calc
    _ = C⁻¹ * (Real.sqrt ((q k : ℝ) / 2))⁻¹ *
        (1 + Real.log ((q k : ℝ) + 1) / Real.log 2) := by
      rw [hform k hpq, mul_inv_rev]
      ac_rfl
    _ ≤ U k := by
      dsimp [U]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hroot : 0 < Real.sqrt ((q k : ℝ) / 2) := by positivity
      have hterm : C⁻¹ * (Real.sqrt ((q k : ℝ) / 2))⁻¹ *
          (1 + Real.log ((q k : ℝ) + 1) / Real.log 2) =
          C⁻¹ * (Real.sqrt ((q k : ℝ) / 2))⁻¹ +
          (C⁻¹ / Real.log 2) * (Real.log ((q k : ℝ) + 1) / Real.sqrt ((q k : ℝ) / 2)) := by
        field_simp [hlog2.ne', hroot.ne', hC.ne']
      rw [hterm]
      apply add_le_add (le_refl _)
      calc
        _ ≤ (C⁻¹ / Real.log 2) * (2 * Real.log (q k) / Real.sqrt ((q k : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hroot.le)
            (div_nonneg (inv_nonneg.mpr hC.le) hlog2.le)
        _ = _ := by ring


private theorem fullTree_gh_tendsto (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    Tendsto (fun k => fullTreeGHLaw μ (hq k) (hμq k)
      (leafContourScale μ hmean hμ1 hexp hq k)) atTop
      (𝓝 (((BGW.ContinuumTrees.VervaatBridge.law.map (fun e => Real.sqrt 2 • e)).map
        BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace).map
          BGW.ContinuumTrees.Coding.forgetToGH)) := by
  have hc : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).2 hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  have hsq := RandomThresholdAux.integrable_step_sq_of_exp μ hexp
  have hfin := memLp_offspring_of_integrable_sq hsq
  have hdom : StableDomain μ 2 (norming (stepLaw μ) 2) :=
    stableDomain_norming_finiteVariance hc hne hfin
  have hDA : ∃ a, StableDomain μ 2 a := ⟨_, hdom⟩
  let B := norming (stepLaw μ) 2
  have hqadm (k : ℕ) : LeafAdmissible μ (q k) := by
    have hpos : 0 < leafOnlyNormalizer μ (q k) := by
      apply (leafOnlyNormalizer_pos_iff_dissection μ (hc.apply_zero_ne_zero hne) (hq k)).2
      rw [← clockwiseDissectionNormalizer_eq]
      exact hμq k
    change bienaymeLaw μ.toMeasure (LocallyFinite.leafCountEvent (q k)) ≠ 0
    rw [bienaymeLaw_leafCountEvent μ hμ1]
    exact hpos.ne'
  let b : ℕ → ℝ := fun k =>
    BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2 q (fun k => B (q k)) k
  have hbpos (k : ℕ) : 0 < b k := by
    apply BGW.ContinuumTrees.FiniteTree.remarkDivisor_pos (θ := 2) hp
    · exact fun k => lt_of_lt_of_le (by norm_num) (hq k)
    · exact fun k => hdom.pos _ (by have := hq k; omega)
  have hct := leaf_deterministic_contour μ hmean hμ1 hexp hqtop hq hμq
  rw [BrownianIdentification.excLaw_two_map_snd] at hct
  have hpaper : Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      (b k)⁻¹ • (toPlaneTree τ).paperContourFunction)) atTop
      (𝓝 (BGW.ContinuumTrees.VervaatBridge.law.map (fun e => Real.sqrt 2 • e))) := by
    apply hct.congr
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hqadm k)] with τ hτ
    have heq := codingTripleAt_eq_paper hp B (q k)
      (hdom.pos _ (by have := hq k; omega)) hτ.1
    rw [show BGW.ContinuumTrees.FiniteTree.remarkDivisor (μ 0).toReal 2
      (fun _ : ℕ => q k) B (q k) = b k from by
        simp only [b, BGW.ContinuumTrees.FiniteTree.remarkDivisor]] at heq
    exact heq
  have hsqi : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) :=
    (Scalar.memLp_step_of_memLp_offspring hfin).integrable_sq
  have hσ : 0 < BGW.Probability.RandomWalk.variance (stepLaw μ) :=
    DomainCriterion.variance_pos_of_integrable_sq (stableDomain_isStableAttracted hdom)
      (integrable_stepLaw hc) hsqi
  have hBinfty : Tendsto (fun k => B (q k)) atTop atTop := by
    have hs : Tendsto (fun k => Real.sqrt ((q k : ℝ) / 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp hqtop).atTop_div_const (by norm_num))
    apply (Tendsto.const_mul_atTop (Real.sqrt_pos.2 hσ) hs).congr'
    filter_upwards with k
    exact (norming_of_integrable_sq hsqi 2 (q k)).symm
  have hNB : Tendsto (fun k => B (q k) / (q k : ℝ)) atTop (𝓝 0) := by
    have hs : Tendsto (fun k => Real.sqrt (2 * (q k : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp hqtop))
    have hz : Tendsto (fun k => Real.sqrt (BGW.Probability.RandomWalk.variance (stepLaw μ)) *
        (Real.sqrt (2 * (q k : ℝ)))⁻¹) atTop
        (𝓝 (Real.sqrt (BGW.Probability.RandomWalk.variance (stepLaw μ)) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hs)
    rw [mul_zero] at hz
    apply hz.congr'
    filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
    change _ = norming (stepLaw μ) 2 (q k) / (q k : ℝ)
    rw [norming_of_integrable_sq hsqi]
    have hqpos : (0 : ℝ) < q k := by exact_mod_cast hk
    have hhalf : Real.sqrt (2 * (q k : ℝ)) = 2 * Real.sqrt ((q k : ℝ) / 2) := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (q k : ℝ) / 2)]
      ring
    have hs4 : Real.sqrt 4 = 2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      norm_num
    rw [hhalf]
    field_simp [hs4, hqpos.ne', (Real.sqrt_pos.2 hσ).ne',
      (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (q k : ℝ) / 2)).ne']
    all_goals nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (q k : ℝ) / 2 by positivity)]
  have hsize : ∀ c : ℝ, 0 < c → c < 1 / (μ 0).toReal →
      Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ((toPlaneTree τ).size : ℝ) < c * (q k : ℝ)}) atTop (𝓝 0) := by
    intro c hcpos hcp
    have hε : 0 < 1 / (μ 0).toReal - c := sub_pos.mpr hcp
    have ht := _root_.BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf
      hc hne hDA hqtop hqadm hε
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
    filter_upwards with k
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hqadm k)] with τ hτ hsmall
    have hkNat : 0 < q k := lt_of_lt_of_le (by norm_num) (hq k)
    have hkpos : (0 : ℝ) < q k := by exact_mod_cast hkNat
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    rw [toPlaneTree_toLocallyFinite] at hsmall
    change (t.size : ℝ) < c * (q k : ℝ) at hsmall
    have hfrac : (t.size : ℝ) / (q k : ℝ) < c := (div_lt_iff₀ hkpos).2 hsmall
    change 1 / (μ 0).toReal - c <
      dist (treeSize t.toLocallyFinite / (q k : ℝ)) (1 / (μ 0).toReal)
    have hneg : (t.size : ℝ) / (q k : ℝ) - 1 / (μ 0).toReal < 0 := by
      linarith
    rw [treeSize_toLocallyFinite, Real.dist_eq, abs_of_neg hneg]
    linarith
  have hroot := BGW.ContinuumTrees.FiniteTree.tendsto_rooted_laws_of_paperContour_remarkDivisor
    (fun k => leafTreeLaw μ (q k)) (fun _ τ => toPlaneTree τ)
    (fun _ => measurable_toPlaneTree) hp (fun k => lt_of_lt_of_le (by norm_num) (hq k))
    (fun k => hdom.pos _ (by have := hq k; omega)) hBinfty hNB hsize hpaper
  have hrootGH := BGW.ContinuumTrees.Coding.tendsto_map_forgetToGH _ hroot
  apply hrootGH.congr
  intro k
  have hT : 0 < leafOnlyNormalizer μ (q k) := by
    apply (leafOnlyNormalizer_pos_iff_dissection μ (hc.apply_zero_ne_zero hne) (hq k)).2
    rw [← clockwiseDissectionNormalizer_eq]
    exact hμq k
  have hleafEvent : 0 < bienaymeLaw μ.toMeasure (LocallyFinite.leafCountEvent (q k)) := by
    rwa [bienaymeLaw_leafCountEvent μ hμ1]
  have hlaw : ((clockwiseDissectionPMF μ (q k) (hμq k)).map
      (fun D => (clockwiseSuccessorDualTree (hq k) D).mirror.toLocallyFinite)).toMeasure =
      (leafTreeLaw μ (q k)).toMeasure := by
    calc
      _ = (bienaymeLaw μ.toMeasure)[|LocallyFinite.leafCountEvent (q k)] := by
        simpa only [val_clockwiseMirroredDualLeafTree] using
          (map_clockwiseDissectionPMF_toMeasure_eq_cond_leafCountEvent μ hμ1 (hq k) hleafEvent)
      _ = (leafTreeLaw μ (q k)).toMeasure := (coe_leafTreeLaw (hqadm k)).symm
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map BGW.ContinuumTrees.Coding.forgetToGH
    (Measure.map (fun τ => BGW.MetricMeasure.toRootedMeasuredGHSpace
      (BGW.ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace (toPlaneTree τ)) |>
        RootedMeasuredGHSpace.scale (b k)⁻¹
          (inv_pos.mpr (BGW.ContinuumTrees.FiniteTree.remarkDivisor_pos (θ := 2) hp
            (fun k => lt_of_lt_of_le (by norm_num) (hq k))
            (fun k => hdom.pos _ (by have := hq k; omega)) k)))
      (leafTreeLaw μ (q k)).toMeasure) = (fullTreeGHLaw μ (hq k) (hμq k)
      (leafContourScale μ hmean hμ1 hexp hq k)).toMeasure
  have hFm : Measurable (fun τ : LocallyFinite.Tree =>
      RootedMeasuredGHSpace.scale (b k)⁻¹
        (inv_pos.mpr (BGW.ContinuumTrees.FiniteTree.remarkDivisor_pos (θ := 2) hp
          (fun k => lt_of_lt_of_le (by norm_num) (hq k))
          (fun k => hdom.pos _ (by have := hq k; omega)) k))
        (BGW.MetricMeasure.toRootedMeasuredGHSpace
          (BGW.ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace (toPlaneTree τ)))) :=
    BGW.ContinuumTrees.FiniteTree.measurable_comp_of_top
      (fun τ : LocallyFinite.Tree => toPlaneTree τ) measurable_toPlaneTree
      (fun t : PlaneTree => RootedMeasuredGHSpace.scale (b k)⁻¹ (inv_pos.mpr (hbpos k))
        (BGW.MetricMeasure.toRootedMeasuredGHSpace
          (BGW.ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t)))
  rw [Measure.map_map BGW.ContinuumTrees.Coding.continuous_forgetToGH.measurable hFm]
  rw [← hlaw]
  let _ : MeasurableSpace (ClockwiseDissection (q k + 1)) := ⊤
  simp only [fullTreeGHLaw]
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  rw [Measure.map_map (BGW.ContinuumTrees.Coding.continuous_forgetToGH.measurable.comp hFm)
    (measurable_of_countable _)]
  change _ = ((clockwiseDissectionPMF μ (q k) (hμq k)).map (fun D => GromovHausdorff.toGHSpace
    (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
      (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))).toMeasure
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [] with D
  simp only [Function.comp_apply, toPlaneTree_toLocallyFinite, leafContourScale, b]
  change BGW.ContinuumTrees.Coding.forgetToGH
    (RootedMeasuredGHSpace.scale ((leafContourScale μ hmean hμ1 hexp hq k : ℝ))
      (leafContourScale μ hmean hμ1 hexp hq k).2
      (BGW.MetricMeasure.toRootedMeasuredGHSpace
        (BGW.ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace
          (clockwiseSuccessorDualTree (hq k) D).mirror))) = _
  exact forget_scale_toRooted _ _

private noncomputable def leafGH {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (c : Set.Ioi (0 : ℝ)) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace
    (ScaledMetric c (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)))

private noncomputable def dissectionProbability (μ : PMF ℕ) {n : ℕ}
    (h : 0 < clockwiseDissectionNormalizer μ n) : ProbabilityMeasure (ClockwiseDissection (n + 1)) :=
  ⟨(clockwiseDissectionPMF μ n h).toMeasure, inferInstance⟩

private theorem clockwiseMirroredDual_scaledLeafGap_le {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (c : Set.Ioi (0 : ℝ)) :
    dist (leafGH hn D c) (GromovHausdorff.toGHSpace
      (ScaledMetric c (clockwiseSuccessorDualTree hn D).mirror.Vertex)) ≤
      (c : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) := by
  let P := plantTree (clockwiseSuccessorDualTree hn D).mirror
  have h₁ : dist (leafGH hn D c) (GromovHausdorff.toGHSpace (ScaledMetric c P.1.Vertex)) ≤
      (c : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) := by
    change GromovHausdorff.ghDist (ScaledMetric c (PlantedLeafPoint P))
      (ScaledMetric c P.1.Vertex) ≤ _
    rw [ghDist_scaledMetric_same]
    exact mul_le_mul_of_nonneg_left (ghDist_clockwiseMirroredDual_leaves_vertices_le_log hn D) c.2.le
  have h₂ : dist (GromovHausdorff.toGHSpace (ScaledMetric c P.1.Vertex))
      (GromovHausdorff.toGHSpace (ScaledMetric c (clockwiseSuccessorDualTree hn D).mirror.Vertex)) ≤
      (c : ℝ) * 1 := by
    change GromovHausdorff.ghDist (ScaledMetric c P.1.Vertex)
      (ScaledMetric c (clockwiseSuccessorDualTree hn D).mirror.Vertex) ≤ _
    rw [ghDist_scaledMetric_same]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [GromovHausdorff.ghDist, dist_comm] using ghDist_plantTree_le _) c.2.le
  calc
    dist (leafGH hn D c) (GromovHausdorff.toGHSpace
      (ScaledMetric c (clockwiseSuccessorDualTree hn D).mirror.Vertex)) ≤
      dist (leafGH hn D c) (GromovHausdorff.toGHSpace (ScaledMetric c P.1.Vertex)) +
        dist (GromovHausdorff.toGHSpace (ScaledMetric c P.1.Vertex))
          (GromovHausdorff.toGHSpace (ScaledMetric c (clockwiseSuccessorDualTree hn D).mirror.Vertex)) :=
      dist_triangle _ _ _
    _ ≤ (c : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) + (c : ℝ) * 1 :=
      add_le_add h₁ h₂
    _ = _ := by ring

private theorem leafTree_gh_tendsto_aux (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    Tendsto (fun k => (dissectionProbability μ (hμq k)).map
      (fun D => leafGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))) atTop
      (𝓝 (((BGW.ContinuumTrees.VervaatBridge.law.map (fun e => Real.sqrt 2 • e)).map
        BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace).map
          BGW.ContinuumTrees.Coding.forgetToGH)) := by
  have hf := fullTree_gh_tendsto μ hmean hμ1 hexp hqtop hq hμq
  obtain ⟨_, _, _, hrate⟩ := leafScalar_asymptotics μ hmean hμ1 hexp hqtop hq
  have hfl : Tendsto (fun k => (dissectionProbability μ (hμq k)).map
      (fun D => GromovHausdorff.toGHSpace
        (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
          (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))) atTop
      (𝓝 (((BGW.ContinuumTrees.VervaatBridge.law.map (fun e => Real.sqrt 2 • e)).map
        BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace).map
          BGW.ContinuumTrees.Coding.forgetToGH)) := by
    apply hf.congr
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    change ((clockwiseDissectionPMF μ (q k) (hμq k)).map (fun D => GromovHausdorff.toGHSpace
      (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
        (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))).toMeasure =
      (clockwiseDissectionPMF μ (q k) (hμq k)).toMeasure.map
        (fun D => GromovHausdorff.toGHSpace
          (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
            (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))
    exact (PMF.toMeasure_map (α := ClockwiseDissection (q k + 1)) (β := GromovHausdorff.GHSpace)
      _ _ (measurable_of_countable _)).symm
  refine (BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
                             (μ := fun k => dissectionProbability μ (hμq k))
    (F := fun k D => leafGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
    (G := fun k D => GromovHausdorff.toGHSpace
      (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
        (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))
    (fun k => measurable_of_countable _)
    (fun k => measurable_of_countable _)
    ?_ hfl)
  · intro ε hε
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_
      tendsto_const_nhds
    have hb := (Metric.tendsto_nhds.mp hrate) ε hε
    filter_upwards [hb] with k hk
    have hempty : {D : ClockwiseDissection (q k + 1) | ε < dist
        (leafGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
        (GromovHausdorff.toGHSpace (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
          (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro D hD
      have hgap := clockwiseMirroredDual_scaledLeafGap_le (hq k) D (leafContourScale μ hmean hμ1 hexp hq k)
      have hk' : dist ((leafContourScale μ hmean hμ1 hexp hq k : ℝ) *
          (1 + Real.log (q k + 1) / Real.log 2)) 0 < ε := by
        simpa only [leafContourScale] using hk
      have hsmall : (leafContourScale μ hmean hμ1 hexp hq k : ℝ) *
          (1 + Real.log (q k + 1) / Real.log 2) < ε := by
        apply (le_abs_self _).trans_lt
        simpa only [Real.dist_eq, sub_zero] using hk'
      have hlt : dist (leafGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
          (GromovHausdorff.toGHSpace (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
            (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex)) < ε := by
        apply hgap.trans_lt
        simpa only [Nat.cast_add, Nat.cast_one] using hsmall
      exact not_lt_of_ge hlt.le hD
    rw [hempty, measureReal_empty]

private noncomputable def plantGH {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (c : Set.Ioi (0 : ℝ)) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace
    (ScaledMetric c (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.Vertex)

private theorem plantTree_gh_tendsto_aux (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    Tendsto (fun k => (dissectionProbability μ (hμq k)).map (fun D =>
      plantGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))) atTop
      (𝓝 (((BGW.ContinuumTrees.VervaatBridge.law.map (fun e => Real.sqrt 2 • e)).map
        BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace).map
          BGW.ContinuumTrees.Coding.forgetToGH)) := by
  have hfl : Tendsto (fun k => (dissectionProbability μ (hμq k)).map
      (fun D => GromovHausdorff.toGHSpace
        (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
          (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))) atTop
      (𝓝 (((BGW.ContinuumTrees.VervaatBridge.law.map (fun e => Real.sqrt 2 • e)).map
        BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace).map
          BGW.ContinuumTrees.Coding.forgetToGH)) := by
    apply (fullTree_gh_tendsto μ hmean hμ1 hexp hqtop hq hμq).congr
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    change ((clockwiseDissectionPMF μ (q k) (hμq k)).map (fun D => GromovHausdorff.toGHSpace
      (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
        (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))).toMeasure =
      (clockwiseDissectionPMF μ (q k) (hμq k)).toMeasure.map
        (fun D => GromovHausdorff.toGHSpace
          (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
            (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))
    exact (PMF.toMeasure_map (α := ClockwiseDissection (q k + 1)) (β := GromovHausdorff.GHSpace)
      _ _ (measurable_of_countable _)).symm
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (μ := fun k => dissectionProbability μ (hμq k))
    (F := fun k D => plantGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
    (G := fun k D => GromovHausdorff.toGHSpace
      (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
        (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))
    (fun k => measurable_of_countable _) (fun k => measurable_of_countable _) ?_ hfl
  intro ε hε
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_
    tendsto_const_nhds
  obtain ⟨hb, _, _, _⟩ := leafScalar_asymptotics μ hmean hμ1 hexp hqtop hq
  have hzero : Tendsto (fun k => (leafContourScale μ hmean hμ1 hexp hq k : ℝ))
      atTop (𝓝 0) := by
    simpa only [leafContourScale, Function.comp_def] using tendsto_inv_atTop_zero.comp hb
  filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with k hk
  have hempty : {D : ClockwiseDissection (q k + 1) | ε < dist
      (plantGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
      (GromovHausdorff.toGHSpace
        (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
          (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex))} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro D hD
    have hgap : dist (plantGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
        (GromovHausdorff.toGHSpace
          (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
            (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex)) ≤
        (leafContourScale μ hmean hμ1 hexp hq k : ℝ) := by
      change GromovHausdorff.ghDist
        (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
          (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror).1.Vertex)
        (ScaledMetric (leafContourScale μ hmean hμ1 hexp hq k)
          (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex) ≤ _
      rw [ghDist_scaledMetric_same]
      have hd : GromovHausdorff.ghDist (plantTree (clockwiseSuccessorDualTree (hq k) D).mirror).1.Vertex
          (clockwiseSuccessorDualTree (hq k) D).mirror.Vertex ≤ 1 := by
        simpa only [GromovHausdorff.ghDist, dist_comm] using
          ghDist_plantTree_le (clockwiseSuccessorDualTree (hq k) D).mirror
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd
        (leafContourScale μ hmean hμ1 hexp hq k).2.le
    have hsmall : (leafContourScale μ hmean hμ1 hexp hq k : ℝ) < ε := by
      apply (le_abs_self _).trans_lt
      simpa only [Real.dist_eq, sub_zero] using hk
    exact not_lt_of_ge (hgap.trans_lt hsmall).le hD
  rw [hempty, measureReal_empty]

private theorem dist_le_twice_gh_point {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (x y : X) :
    dist x y ≤ 2 * dist (GromovHausdorff.toGHSpace X)
      (GromovHausdorff.toGHSpace PUnit.{1}) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, heq⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X PUnit.{1}
  have hr : Set.range Ψ = {Ψ PUnit.unit} := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      congr
    · intro h
      exact ⟨PUnit.unit, h.symm⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty Φ) (Set.range_nonempty Ψ)
    (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have hx := Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) hfin
  have hy := Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) hfin
  rw [hr, Metric.infDist_singleton] at hx hy
  change dist (GromovHausdorff.toGHSpace X) (GromovHausdorff.toGHSpace PUnit.{1}) = _ at heq
  rw [hr] at heq
  rw [← heq] at hx hy
  calc
    dist x y = dist (Φ x) (Φ y) := (hΦ.dist_eq x y).symm
    _ ≤ dist (Φ x) (Ψ PUnit.unit) + dist (Φ y) (Ψ PUnit.unit) :=
      dist_triangle_right _ _ _
    _ ≤ _ := by linarith

private theorem diam_le_scaled_ghRadius (t : BGW.PlaneTree) (c : Set.Ioi (0 : ℝ)) :
    (c : ℝ) * Metric.diam (Set.univ : Set (plantTree t).1.Vertex) ≤
      2 * dist (GromovHausdorff.toGHSpace (ScaledMetric c (plantTree t).1.Vertex))
        (GromovHausdorff.toGHSpace PUnit.{1}) := by
  let R := 2 * dist (GromovHausdorff.toGHSpace (ScaledMetric c (plantTree t).1.Vertex))
    (GromovHausdorff.toGHSpace PUnit.{1})
  have hD : Metric.diam (Set.univ : Set (plantTree t).1.Vertex) ≤ (c : ℝ)⁻¹ * R := by
    apply Metric.diam_le_of_forall_dist_le
      (mul_nonneg (inv_nonneg.mpr c.2.le) (mul_nonneg zero_le_two dist_nonneg))
    intro x _ y _
    have h := dist_le_twice_gh_point
      (ScaledMetric.toScaled c x) (ScaledMetric.toScaled c y)
    change (c : ℝ) * dist x y ≤ R at h
    calc
      dist x y = (c : ℝ)⁻¹ * ((c : ℝ) * dist x y) := by field_simp [c.2.ne']
      _ ≤ (c : ℝ)⁻¹ * R := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr c.2.le)
  calc
    (c : ℝ) * Metric.diam (Set.univ : Set (plantTree t).1.Vertex) ≤
        (c : ℝ) * ((c : ℝ)⁻¹ * R) := mul_le_mul_of_nonneg_left hD c.2.le
    _ = R := by field_simp [c.2.ne']

private theorem lt_ghRadius_of_large_diam (t : BGW.PlaneTree)
    {b r M K : ℝ} {N : ℕ} (hb : 0 < b) (hr : 0 < r)
    (hbr : r * Real.sqrt N = b) (hKr : K < M / r)
    (hlarge : M * Real.sqrt N < Metric.diam (Set.univ : Set (plantTree t).1.Vertex)) :
    K < 2 * dist (GromovHausdorff.toGHSpace
      (ScaledMetric ⟨b⁻¹, inv_pos.mpr hb⟩ (plantTree t).1.Vertex))
      (GromovHausdorff.toGHSpace PUnit.{1}) := by
  have hsqrt : 0 < Real.sqrt (N : ℝ) := by
    by_contra! h
    have hle : (N : ℝ) ≤ 0 := Real.sqrt_eq_zero'.mp (le_antisymm h (Real.sqrt_nonneg _))
    have hz : (N : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    have hN : N = 0 := by exact_mod_cast hz
    subst N
    norm_num at hbr
    linarith
  calc
    K < M / r := hKr
    _ = b⁻¹ * (M * Real.sqrt (N : ℝ)) := by
      rw [← hbr]
      field_simp [hr.ne', hsqrt.ne']
    _ < b⁻¹ * Metric.diam (Set.univ : Set (plantTree t).1.Vertex) :=
      mul_lt_mul_of_pos_left hlarge (inv_pos.mpr hb)
    _ ≤ _ := diam_le_scaled_ghRadius t ⟨b⁻¹, inv_pos.mpr hb⟩

private theorem tight_gh_radius {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → ProbabilityMeasure (Ω n))
    (G : (n : ℕ) → Ω n → GromovHausdorff.GHSpace)
    (hG : ∀ k, Measurable (G k)) {Q : ProbabilityMeasure GromovHausdorff.GHSpace}
    (hlim : Tendsto (fun k => (P k).map (G k)) atTop (𝓝 Q)) :
    ∀ ε > 0, ∃ M > 0, ∀ k, (P k : Measure (Ω k)).real
      {τ | M < 2 * dist (G k τ) (GromovHausdorff.toGHSpace PUnit.{1})} < ε := by
  intro ε hε
  let L := fun k => (P k).map (G k)
  have hcompact : IsCompact (Set.insert Q (Set.range L)) := hlim.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := Set.insert Q (Set.range L)) (by rw [hcompact.isClosed.closure_eq]; exact hcompact)
  obtain ⟨K, hK, hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (f := fun z : GromovHausdorff.GHSpace =>
      2 * dist z (GromovHausdorff.toGHSpace PUnit.{1})) (by fun_prop)
  let M := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 0]
  refine ⟨M, hM, fun k => ?_⟩
  have hpK := hp (L k).toMeasure ⟨L k, Set.mem_insert_of_mem _ (Set.mem_range_self k), rfl⟩
  change (L k).toMeasure Kᶜ ≤ _ at hpK
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hG k)
    hK.measurableSet.compl] at hpK
  have hpKreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpK
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hpKreal
  have hsub : {τ | M < 2 * dist (G k τ) (GromovHausdorff.toGHSpace PUnit.{1})} ⊆
      {τ | G k τ ∉ K} := by
    intro τ hτ hmem
    exact (not_lt_of_ge ((hC ⟨G k τ, hmem, rfl⟩).trans hCM.le)) hτ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    (hpKreal.trans_lt (half_lt_self hε))

private theorem tight_plantTree_ghRadius (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    ∀ ε > 0, ∃ M > 0, ∀ k,
      (dissectionProbability μ (hμq k) : Measure (ClockwiseDissection (q k + 1))).real {D |
        M < 2 * dist (plantGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
          (GromovHausdorff.toGHSpace PUnit.{1})} < ε := by
  exact tight_gh_radius
    (P := fun k => dissectionProbability μ (hμq k))
    (G := fun k D => plantGH (hq k) D (leafContourScale μ hmean hμ1 hexp hq k))
    (fun k => measurable_from_top)
    (plantTree_gh_tendsto_aux μ hmean hμ1 hexp hqtop hq hμq)

end BGW.Combinatorics.Dissection.GaussianLimitAux
