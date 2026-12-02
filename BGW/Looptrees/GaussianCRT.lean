/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.GaussianIdentification
public import BGW.Looptrees.DiscreteComparison
public import BGW.ContinuumTrees.CodingGH
public import BGW.ContinuumTrees.LeafMeasure
public import BGW.StableTrees.ExactContourJoint
public import BGW.StableTrees.ExactPair
public import BGW.StableTrees.SurvivalScale
public import BGW.MetricMeasure.ScaledGHDist

import BGW.Looptrees.LoopCodingGH
import all BGW.Looptrees.GaussianCRTAuxGHLaw
import all BGW.Looptrees.GaussianCRTAuxJoint
import all BGW.Looptrees.GaussianCRTAuxUniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent uniform vertices and Gaussian looptree limits

This module relates independent uniform-time vertex sampling to the averaged exact-size law.
The Gaussian convergence results use the Gaussian-identification interface and
exact-size contour, height, and GH comparison interfaces.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal Topology

namespace BGW.Looptrees

open BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open BGW.MetricMeasure GromovHausdorff
open BGW.StableTrees.DiscreteForest BGW.StableTrees.ExactContour
open BGW.StableTrees.TailPair

attribute [local instance] ghMeasurableSpace ghBorelSpace

/-- Probability of a vertex event on an exact-size tree and an independent uniform time. The
quantile `LeafMeasure.rank` is a genuine DFS index because `finiteTreeOrLeaf` is always finite.
At inadmissible `n`, `exactTreeLaw` is `dirac leaf`, so `A` is evaluated on the leaf at rank zero;
for the always-true event this probability is `1`, whereas the averaged exact-size sum is `0`. -/
noncomputable def exactIndependentUniformVertexProbability (μ : PMF ℕ) (n : ℕ)
    (A : (τ : PlaneTree) → Fin τ.size → Prop) : ℝ :=
  (((exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).prod
    (volume : Measure unitInterval)).real {z |
      A (finiteTreeOrLeaf z.1)
        ⟨LeafMeasure.rank (finiteTreeOrLeaf z.1).size z.2,
          LeafMeasure.rank_lt _ (finiteTreeOrLeaf z.1).size_pos z.2⟩})

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

private theorem ae_exactPlaneTreeLaw_size (μ : PMF ℕ) {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactPlaneTreeLaw μ n : Measure PlaneTree), τ.size = n := by
  change ∀ᵐ τ ∂Measure.map finiteTreeOrLeaf (exactTreeLaw μ n : Measure LocallyFinite.Tree),
    τ.size = n
  apply (ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable
    (MeasurableSet.of_discrete : MeasurableSet {τ : PlaneTree | τ.size = n})).2
  filter_upwards [ae_exactTreeLaw_finite_size hn] with τ hτ using hτ.2

private theorem volume_real_rank_event (τ : PlaneTree)
    (A : (ρ : PlaneTree) → Fin ρ.size → Prop) :
    (volume : Measure unitInterval).real {s |
      A τ ⟨LeafMeasure.rank τ.size s,
        LeafMeasure.rank_lt _ τ.size_pos s⟩} =
      (τ.size : ℝ)⁻¹ * ∑ i : Fin τ.size, if A τ i then (1 : ℝ) else 0 := by
  let E : Set ℕ := {i | ∃ hi : i < τ.size, A τ ⟨i, hi⟩}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hpre : LeafMeasure.rank τ.size ⁻¹' E = {s |
      A τ ⟨LeafMeasure.rank τ.size s,
        LeafMeasure.rank_lt _ τ.size_pos s⟩} := by
    ext s
    constructor
    · rintro ⟨hi, hA⟩
      exact hA
    · intro hA
      exact ⟨LeafMeasure.rank_lt _ τ.size_pos s, hA⟩
  rw [← hpre, measureReal_def,
    ← Measure.map_apply (LeafMeasure.measurable_rank τ.size) hE,
    LeafMeasure.map_rank_volume_nat _ τ.size_pos]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i hi =>
    ENNReal.mul_ne_top (by simp [τ.size_pos.ne']) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Measure.dirac_apply _ E]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hAi : A τ i
  · have hmem : (i : ℕ) ∈ E := ⟨i.isLt, hAi⟩
    simp [Set.indicator_of_mem, hmem, hAi]
  · have hnot : (i : ℕ) ∉ E := by
      intro h
      obtain ⟨hi', hA⟩ := h
      exact hAi hA
    simp [Set.indicator_of_notMem, hnot, hAi]

/-- At an admissible size, independent uniform vertex sampling agrees with the averaged exact-size
probability by the exact empirical law. Admissibility is necessary because of the leaf fallback
at inadmissible sizes. -/
theorem exactIndependentUniformVertexProbability_eq_exactUniformVertexProbability
    (μ : PMF ℕ) {n : ℕ} (hn : Admissible μ n)
    (A : (τ : PlaneTree) → Fin τ.size → Prop) :
    exactIndependentUniformVertexProbability μ n A =
      exactUniformVertexProbability μ n A := by
  let F (τ : PlaneTree) (s : unitInterval) : Fin τ.size :=
    ⟨LeafMeasure.rank τ.size s, LeafMeasure.rank_lt _ τ.size_pos s⟩
  let E : Set (LocallyFinite.Tree × unitInterval) := {z |
    A (finiteTreeOrLeaf z.1)
      ⟨LeafMeasure.rank (finiteTreeOrLeaf z.1).size z.2,
        LeafMeasure.rank_lt _ (finiteTreeOrLeaf z.1).size_pos z.2⟩}
  have hF (τ : PlaneTree) : Measurable (F τ) := by
    apply measurable_to_countable'
    intro i
    have hset : F τ ⁻¹' {i} = LeafMeasure.rank τ.size ⁻¹' {(i : ℕ)} := by
      ext s
      simp [F, Fin.ext_iff]
    rw [hset]
    exact LeafMeasure.measurable_rank τ.size (MeasurableSet.singleton (i : ℕ))
  have hEeq : E = ⋃ τ : PlaneTree,
      (finiteTreeOrLeaf ⁻¹' {τ}) ×ˢ (F τ ⁻¹' {i | A τ i}) := by
    ext z
    constructor
    · intro hz
      apply Set.mem_iUnion.mpr
      refine ⟨finiteTreeOrLeaf z.1, rfl, hz⟩
    · intro hz
      obtain ⟨τ, hdec, hA⟩ := Set.mem_iUnion.mp hz
      change finiteTreeOrLeaf z.1 = τ at hdec
      change A (finiteTreeOrLeaf z.1) _
      rw [hdec]
      exact hA
  have hE : MeasurableSet E := by
    rw [hEeq]
    apply MeasurableSet.iUnion
    intro τ
    exact (measurable_finiteTreeOrLeaf (MeasurableSet.singleton τ)).prod
      (hF τ MeasurableSet.of_discrete)
  change ((exactTreeLaw μ n : Measure LocallyFinite.Tree).prod
    (volume : Measure unitInterval)).real E = _
  rw [measureReal_def, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  have h_integral :
      (∫ ρ, (volume : Measure unitInterval).real (Prod.mk ρ ⁻¹' E)
        ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree)) =
      ∫ τ, (n : ℝ)⁻¹ * ∑ i : Fin τ.size, if A τ i then (1 : ℝ) else 0
        ∂(exactPlaneTreeLaw μ n : Measure PlaneTree) := by
    unfold exactPlaneTreeLaw
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map measurable_finiteTreeOrLeaf.aemeasurable
      measurable_from_top.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_exactTreeLaw_finite_size hn] with ρ hρ
    obtain ⟨τ, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff ρ).mpr hρ.1
    rw [← hρ.2]
    simpa only [E, F, Set.preimage_ofPred_eq] using
      volume_real_rank_event (finiteTreeOrLeaf τ.toLocallyFinite) A
  simp only [← measureReal_def]
  rw [h_integral, ← exactUniformVertexProbability_eq_integral μ hn A]

/-- The Gaussian residual at an independent uniform DFS rank on the exact-size tree.
The proof rewrites pointwise by
`exactIndependentUniformVertexProbability_eq_exactUniformVertexProbability`, then applies only
`tendsto_exactLoopHeight_identification`. -/
theorem tendsto_exactUniformLoopHeight_identification {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => exactIndependentUniformVertexProbability μ (q k) (fun τ i =>
      ε * B (q k) < |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
        (1 - evenMass μ / 4) * (τ.height i : ℝ)|)) atTop (𝓝 0) := by
  simpa only [exactIndependentUniformVertexProbability_eq_exactUniformVertexProbability μ
    (hq _)] using tendsto_exactLoopHeight_identification h hqtop hq hε

private theorem measureReal_le_of_rank_event {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n)
    (A : (τ : PlaneTree) → Fin τ.size → Prop) (E : Set PlaneTree) {d : ℝ} (hd : 0 < d)
    (hE : ∀ τ ∈ E, τ.size = n → d ≤ (volume : Measure unitInterval).real {s |
      A τ ⟨LeafMeasure.rank τ.size s, LeafMeasure.rank_lt _ τ.size_pos s⟩}) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree).real E ≤
      exactUniformVertexProbability μ n A / d := by
  let P : Measure PlaneTree := exactPlaneTreeLaw μ n
  let F (τ : PlaneTree) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i : Fin τ.size, if A τ i then (1 : ℝ) else 0
  have hF (τ : PlaneTree) (hτ : τ.size = n) :
      F τ = (volume : Measure unitInterval).real {s |
        A τ ⟨LeafMeasure.rank τ.size s, LeafMeasure.rank_lt _ τ.size_pos s⟩} := by
    rw [volume_real_rank_event]
    simp only [F, ← hτ]
  have hFm : Integrable F P := by
    refine Integrable.of_bound (C := 1) measurable_from_top.aestronglyMeasurable ?_
    filter_upwards [ae_exactPlaneTreeLaw_size μ hn] with τ hτ
    rw [hF τ hτ, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [exactUniformVertexProbability_eq_integral μ hn, le_div_iff₀ hd, mul_comm]
  have hEm : MeasurableSet E := MeasurableSet.of_discrete
  have hIm : Integrable (E.indicator (fun _ => d)) P :=
    (integrable_const d).indicator hEm
  have hle : ∫ τ, E.indicator (fun _ => d) τ ∂P ≤ ∫ τ, F τ ∂P := by
    apply integral_mono_ae hIm hFm
    filter_upwards [ae_exactPlaneTreeLaw_size μ hn] with τ hτ
    rw [hF τ hτ]
    by_cases hmem : τ ∈ E
    · rw [Set.indicator_of_mem hmem]
      exact hE τ hmem hτ
    · rw [Set.indicator_of_notMem hmem]
      exact measureReal_nonneg
  rwa [integral_indicator_const _ hEm, smul_eq_mul, mul_comm] at hle

private theorem tendsto_exactLoopHeight_uniformError {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {r : ℝ}
    (hr : Tendsto (fun k => (q k : ℝ) / (B (q k)) ^ 2) atTop (𝓝 r)) :
    ∀ ε > 0, Tendsto (fun k =>
      (exactTreeLaw μ (q k) : Measure BGW.LocallyFinite.Tree).real
        {τ | ε < dist (loopHeightPath B (q k) (finiteTreeOrLeaf τ))
          ((1 / 2 + (1 - evenMass μ / 4) * r) • treeHeightPath B (q k) 1 τ)})
      atTop (𝓝 0) := by
  intro ε hε
  let b := 1 - evenMass μ / 4
  let c := 1 / 2 + b * r
  let P k : Measure PlaneTree := exactPlaneTreeLaw μ (q k)
  let X k (τ : PlaneTree) : C(unitInterval, ℝ) :=
    treeHeightPath B (q k) 1 τ.toLocallyFinite
  let D k : Set PlaneTree := {τ | ε < dist (loopHeightPath B (q k) τ) (c • X k τ)}
  have htransport k : (exactTreeLaw μ (q k) : Measure BGW.LocallyFinite.Tree).real
      {τ | ε < dist (loopHeightPath B (q k) (finiteTreeOrLeaf τ))
        (c • treeHeightPath B (q k) 1 τ)} = (P k).real (D k) := by
    have he := exactPlaneTreeLaw_real_eq (hq k) (fun τ =>
      ε < dist (loopHeightPath B (q k) (finiteTreeOrLeaf τ)) (c • treeHeightPath B (q k) 1 τ))
    refine he.symm.trans (congrArg (fun E => (P k).real E) ?_)
    ext τ
    exact iff_of_eq (congrArg (fun f : C(unitInterval, ℝ) => ε < dist f (c • X k τ))
      (congrArg (loopHeightPath B (q k)) (finiteTreeOrLeaf_toLocallyFinite τ)))
  change Tendsto (fun k => (exactTreeLaw μ (q k) : Measure BGW.LocallyFinite.Tree).real
    {τ | ε < dist (loopHeightPath B (q k) (finiteTreeOrLeaf τ))
      (c • treeHeightPath B (q k) 1 τ)}) atTop (𝓝 0)
  simp only [htransport]
  refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
  let η := ε / (2 * (1 + |c|))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : (1 + |c|) * η ≤ ε / 2 := by
    apply le_of_eq
    dsimp [η]
    have hc : 0 < 1 + |c| := by positivity
    field_simp
  obtain ⟨δL, hδL, hL⟩ := tendsto_exactLoopHeight_modulus h hqtop hq hη
    (show 0 < ρ / 4 by positivity)
  obtain ⟨M, hM, δH, hδH, hH⟩ := eventually_exactHeight_bounds h hqtop hq hη
    (show 0 < ρ / 4 by positivity)
  let d := min (1 / 4) (min (δL / 3) (δH / 3))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1 / 4 := min_le_left _ _
  have hdL : 3 * d ≤ δL := by
    have hd0 : d ≤ δL / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hdH : 3 * d ≤ δH := by
    have hd0 : d ≤ δH / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let a : ℝ≥0 := ⟨1 - d, by linarith⟩
  have ha : a ∈ Ioo (0 : ℝ≥0) 1 := by
    constructor
    · change (0 : ℝ) < 1 - d
      linarith
    · change 1 - d < (1 : ℝ)
      linarith
  have hW := eventually_exactPair_prefix_close h hqtop hq ha
    (show 0 < ε / 4 by positivity) (show 0 < ρ / 4 by positivity)
  let A k (τ : PlaneTree) (i : Fin τ.size) : Prop :=
    ε / 8 * B (q k) <
      |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 - b * (τ.height i : ℝ)|
  have hR : Tendsto (fun k => exactUniformVertexProbability μ (q k) (A k)) atTop (𝓝 0) := by
    simpa only [exactIndependentUniformVertexProbability_eq_exactUniformVertexProbability μ
      (hq _)] using tendsto_exactUniformLoopHeight_identification h hqtop hq
        (show 0 < ε / 8 by positivity)
  have hmesh : ∀ᶠ k in atTop, 1 / (q k : ℝ) ≤ d :=
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hqtop).eventually_le_const hd
  have hscale : ∀ᶠ k in atTop, |b * ((q k : ℝ) / (B (q k)) ^ 2 - r)| < ε / 8 / M := by
    have ht : Tendsto (fun k => |b * ((q k : ℝ) / (B (q k)) ^ 2 - r)|) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero, abs_zero] using ((hr.sub_const r).const_mul b).abs
    exact ht.eventually_lt_const (by positivity)
  filter_upwards [hL, hW, hmesh, hscale,
    hR.eventually_lt_const (show 0 < ρ / 4 * d by positivity)] with k hkL hkW hkmesh hkS hkR
  let E₁ : Set PlaneTree := {τ | η < loopHeightOscillation B (q k) δL τ}
  let E₂ : Set PlaneTree := {τ | ¬ (∀ t, |X k τ t| ≤ M) ∨
    ¬ ∀ s t : unitInterval, |(s : ℝ) - t| ≤ δH → |X k τ s - X k τ t| ≤ η}
  let E₃ : Set PlaneTree := {τ | ¬ ∀ t, |(treePairPath B (q k) a τ.toLocallyFinite).1 t -
    (treePairPath B (q k) a τ.toLocallyFinite).2 t| ≤ ε / 4}
  let E := D k \ ((E₁ ∪ E₂) ∪ E₃)
  have hkE : (P k).real E ≤ exactUniformVertexProbability μ (q k) (A k) / d := by
    apply measureReal_le_of_rank_event (hq k) (A k) E hd
    intro τ hτ hsize
    have hbad : ε < dist (loopHeightPath B (q k) τ) (c • X k τ) := hτ.1
    have h₁ : τ ∉ E₁ := fun he => hτ.2 (Or.inl (Or.inl he))
    have h₂ : τ ∉ E₂ := fun he => hτ.2 (Or.inl (Or.inr he))
    have h₃ : τ ∉ E₃ := fun he => hτ.2 (Or.inr he)
    have hLoop := (loopHeightOscillation_le_iff B (q k) δL τ hη.le).1 (le_of_not_gt h₁)
    have hHeight : ∀ s t : unitInterval, |(s : ℝ) - t| ≤ 3 * d →
        |X k τ s - X k τ t| ≤ η :=
      fun s t hst => (not_not.mp (fun hn => h₂ (Or.inr hn))) s t (hst.trans hdH)
    have hBound : ∀ t, |X k τ t| ≤ M := not_not.mp (fun hn => h₂ (Or.inl hn))
    have hClose : ∀ t, |(treePairPath B (q k) a τ.toLocallyFinite).1 t -
        (treePairPath B (q k) a τ.toLocallyFinite).2 t| ≤ ε / 4 := not_not.mp h₃
    have hScaled t : |(b * ((q k : ℝ) / (B (q k)) ^ 2 - r)) * X k τ t| ≤ ε / 8 := by
      rw [abs_mul]
      exact (mul_le_mul hkS.le (hBound t) (abs_nonneg _) (by positivity)).trans
        (by rw [div_mul_cancel₀ _ hM.ne'])
    have hsmallLoop := (loopHeightOscillation_le_iff B (q k) (3 * d) τ hη.le).2
      (fun s t hst => hLoop s t (hst.trans hdL))
    have hpos := norming_pos_of_admissible h (hq k)
    have hnode (n : ℕ) (hn : τ.size = n) (hnB : 0 < B n) (hnmesh : 1 / (n : ℝ) ≤ d)
        (hloop : loopHeightOscillation B n (3 * d) τ ≤ η)
        (hheight : ∀ s t : unitInterval, |(s : ℝ) - t| ≤ 3 * d →
          |treeHeightPath B n 1 τ.toLocallyFinite s -
            treeHeightPath B n 1 τ.toLocallyFinite t| ≤ η)
        (hprefix : ∀ t, |(treePairPath B n a τ.toLocallyFinite).1 t -
          (treePairPath B n a τ.toLocallyFinite).2 t| ≤ ε / 4)
        (hs : ∀ t, |(b * ((n : ℝ) / (B n) ^ 2 - r)) *
          treeHeightPath B n 1 τ.toLocallyFinite t| ≤ ε / 8)
        (hD : ε < dist (loopHeightPath B n τ) (c • treeHeightPath B n 1 τ.toLocallyFinite)) :
        d ≤ (volume : Measure unitInterval).real {s |
          let i : Fin τ.size :=
            ⟨LeafMeasure.rank τ.size s, LeafMeasure.rank_lt _ τ.size_pos s⟩
          ε / 8 * B n <
          |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 - b * (τ.height i : ℝ)|} := by
      subst n
      exact sample_interval_subset_residual B τ hnB hε hd hd' hnmesh rfl ha.2.le
        hη' hloop hheight hprefix hs hD
    exact hnode (q k) hsize hpos hkmesh hsmallLoop hHeight hClose hScaled hbad
  have hadd : (P k).real (D k) ≤
      ((P k).real E₁ + (P k).real E₂) + (P k).real E₃ + (P k).real E := by
    have hsub : D k ⊆ ((E₁ ∪ E₂) ∪ E₃) ∪ E := fun τ hτ =>
      if hmem : τ ∈ (E₁ ∪ E₂) ∪ E₃ then Or.inl hmem else Or.inr ⟨hτ, hmem⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hkE' := hkE.trans_lt ((div_lt_iff₀ hd).2 hkR)
  linarith [hH k, show (P k).real E₁ < ρ / 4 from hkL,
    show (P k).real E₂ < ρ / 4 from hH k, show (P k).real E₃ < ρ / 4 from hkW]

/-! ### Joint Gaussian limit and GH consequences -/

/-- Joint convergence of contour, height and loop height on one exact-size tree and one clock.
With `r = lim q_k / B(q_k)^2`, the common excursion height `p.2 = √2 e` gives third scale
`1/2 + (1 - evenMass μ / 4) * r`. The height and loop-height moduli amplify a large uniform
error into a positive mass of bad ranks. The exact walk/height prefixes identify the walk
term of the residual on the interval of sampled ranks. -/
theorem tendsto_exactContourHeightLoopHeight_of_scale {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {r : ℝ}
    (hr : Tendsto (fun k => (q k : ℝ) / (B (q k)) ^ 2) atTop (𝓝 r)) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        loopHeightPath B (q k) (finiteTreeOrLeaf τ)))) atTop
      (𝓝 ((excLaw 2).map (fun p =>
        (p.2, p.2, (1 / 2 + (1 - evenMass μ / 4) * r) • p.2)))) := by
  apply tendsto_contourHeightLoopHeight_of_uniformError h hqtop hq
  exact tendsto_exactLoopHeight_uniformError h hqtop hq hr

/-- Scale-parametric Gaussian CRT theorem for exact-size looptrees in GH distribution. The limit
is coded by `(1/2 + (1 - evenMass μ / 4) * r) • p.2`, where `p.2 = √2 e`. The GH law is a
pushforward to `GHSpace`, not the stable-looptree law. -/
theorem tendsto_exactLoop_gh_crt_of_scale {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {r : ℝ}
    (hr : Tendsto (fun k => (q k : ℝ) / (B (q k)) ^ 2) atTop (𝓝 r)) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ,
        ⟨B (q k), norming_pos_of_admissible h (hq k)⟩))) atTop
      (𝓝 ((excLaw 2).map (fun p =>
        toGHSpace (Coding.Space ((1 / 2 + (1 - evenMass μ / 4) * r) • p.2))))) := by
  have hr₀ : 0 ≤ r := ge_of_tendsto hr (Eventually.of_forall fun _ => by positivity)
  have hm : evenMass μ ≤ 1 := measureReal_le_one
  have ha : 0 ≤ 1 / 2 + (1 - evenMass μ / 4) * r := by
    have hmass : 0 ≤ 1 - evenMass μ / 4 := by linarith
    exact add_nonneg (by norm_num) (mul_nonneg hmass hr₀)
  exact tendsto_exactLoopGH_of_paths h hqtop hq ha
    (tendsto_exactContourHeightLoopHeight_of_scale h hqtop hq hr)

/-- Infinite-variance Gaussian CRT wrapper. Nonintegrability of the squared Łukasiewicz step
forces `n / B_n^2 → 0` by `SurvivalScale`, so the limiting coding scale is exactly `1/2`.
-/
theorem tendsto_exactLoop_gh_crt_infiniteVariance {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ))
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ,
        ⟨B (q k), norming_pos_of_admissible h (hq k)⟩))) atTop
      (𝓝 ((excLaw 2).map (fun p =>
        toGHSpace (Coding.Space ((1 / 2 : ℝ) • p.2))))) := by
  have hr : Tendsto (fun k => (q k : ℝ) / (B (q k)) ^ 2) atTop (𝓝 (0 : ℝ)) :=
    (Survival.tendsto_natCast_div_norming_sq_infiniteVariance h hsq).comp hqtop
  rw [show (1 / 2 : ℝ) = 1 / 2 + (1 - evenMass μ / 4) * 0 by ring]
  exact tendsto_exactLoop_gh_crt_of_scale h hqtop hq hr

end BGW.Looptrees
