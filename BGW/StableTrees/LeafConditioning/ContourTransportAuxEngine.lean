/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
public import BGW.StableTrees.LeafConditioning.Coding.Defs
public import BGW.StableTrees.JointExcursion
public import BGW.StableTrees.ExactContourPaths
public import BGW.StableTrees.RealAttractionInteger
import BGW.StableTrees.ExactContourCompact
import BGW.StableTrees.ExactContourGlobal
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Attraction.TransformConvergence
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.RealAttractionBounds
import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs
import BGW.Skorokhod.OptionalGaps

/-!
# Generic contour transport engine

Implementation helpers for `ContourTransport`: stable norming, compact containment, endpoint
reflection and scalar norming transfer at a diverging random tree size.
-/

namespace BGW.StableTrees.LeafConditioning.ContourTransportAux

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.Attraction
open BGW.StableTrees.ExactContour
open Set
open scoped ENNReal NNReal Topology

noncomputable section

theorem exists_stableDomain_ratio {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    ∃ B' : ℕ → ℝ, StableDomain μ θ B' ∧
      Tendsto (fun n => B n / B' n) atTop (𝓝 1) := by
  have hatt :=
    BGW.StableTrees.LeafConditioning.Coding.Norming.isStableAttracted_of_isRealStableAttracted hB
  have hmean : BGW.Probability.RandomWalk.mean (stepLaw μ) = 0 := Attraction.mean_stepLaw hc
  have hattm : Attraction.IsStableAttracted (stepLaw μ) θ
      (BGW.Probability.RandomWalk.mean (stepLaw μ)) B := by rwa [hmean]
  have hcanm := Attraction.Norming.locallimit_i (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩
  have hmono := (Attraction.Norming.locallimit_ii (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩).1
  have hcan : Attraction.IsStableAttracted (stepLaw μ) θ 0
      (Attraction.norming (stepLaw μ) θ) := by rwa [hmean] at hcanm
  obtain ⟨B', hEq, hdom⟩ := hcan.exists_stableDomain hc hne hmono
  refine ⟨B', hdom, ?_⟩
  have hratio := Attraction.TransformConvergence.norming_ratio_tendsto_one
    (stepLaw μ) hatt hcan
  apply hratio.congr'
  filter_upwards [hEq] with n hn
  rw [hn]




noncomputable def sizeHeight (B : ℕ → ℝ) (a : ℝ≥0) (τ : LocallyFinite.Tree) :=
  TailPair.treeHeightPath B (treeSize τ) a τ

noncomputable def sizeContour (B : ℕ → ℝ) (a : ℝ≥0) (τ : LocallyFinite.Tree) :=
  ExactContour.treeContourPath B (treeSize τ) a τ

theorem measurable_sizeHeight (B : ℕ → ℝ) (a : ℝ≥0) :
    Measurable (sizeHeight B a) :=
  measurable_comp_nat measurable_treeSize (fun n => TailPair.measurable_treeHeightPath B n a)

theorem measurable_sizeContour (B : ℕ → ℝ) (a : ℝ≥0) :
    Measurable (sizeContour B a) :=
  measurable_comp_nat measurable_treeSize (fun n => ExactContour.measurable_treeContourPath B n a)

theorem tendsto_sizeHeight {θ : ℝ} {B : ℕ → ℝ}
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le)))) :
    Tendsto (fun k => (P k).map (sizeHeight B a)) atTop
      (𝓝 (((excLaw θ).map (restrictPair ha.2.le)).map Prod.snd)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hpair a ha) continuous_snd
  have heq (k : ℕ) : ((P k).map (GeneralAFunctional.sizePair B a)).map Prod.snd =
      (P k).map (sizeHeight B a) := by
    apply Subtype.ext
    change ((P k).toMeasure.map (GeneralAFunctional.sizePair B a)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (GeneralAFunctional.measurable_sizePair B a)]
    rfl
  exact ht.congr fun k => heq k



theorem compact_containment {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : Tendsto P atTop (𝓝 Q)) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ ∀ n, (P n).toMeasure Kᶜ ≤ ENNReal.ofReal η := by
  have hc : IsCompact (insert Q (Set.range P)) := hP.isCompact_insert_range
  have ht := isTightMeasureSet_of_isCompact_closure
    (S := insert Q (Set.range P)) (by rw [hc.isClosed.closure_eq]; exact hc)
  obtain ⟨K, hK, hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  refine ⟨K, hK, fun n => ?_⟩
  exact hp (P n).toMeasure ⟨P n, Set.mem_insert_of_mem _ (Set.mem_range_self n), rfl⟩



theorem tendsto_prefix_contour_error {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B)
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < ExactContour.contourHeightError B (treeSize τ) a τ}) atTop (𝓝 0) := by
  let a' : ℝ≥0 := (a + 1) / 2
  have haa' : a < a' := by
    change (a : ℝ) < (a' : ℝ)
    dsimp [a']
    linarith [show (a : ℝ) < 1 from ha.2]
  have ha' : a' ∈ Set.Ioo (0 : ℝ≥0) 1 := by
    refine ⟨ha.1.trans haa', ?_⟩
    change (a' : ℝ) < 1
    dsimp [a']
    linarith [show (a : ℝ) < 1 from ha.2]
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, hp⟩ := compact_containment
    (tendsto_sizeHeight ha' P hpair)
      (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ExactContour.eventually_contourHeightError_le_of_compact h haa' ha'.2 K hK hε)
  filter_upwards [hsize (max N 1)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {τ | ε < ExactContour.contourHeightError B (treeSize τ) a τ} ≤ᵐ[
      (P k).toMeasure] {τ | sizeHeight B a' τ ∉ K} := by
    filter_upwards [hk] with τ hτ hbad
    intro hgood
    have hn : 0 < treeSize τ := (le_max_right N 1).trans hτ
    obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff τ).mpr (by
      by_contra hf
      have hz := treeSize_of_not_finiteVertices hf
      omega)
    dsimp only [sizeHeight] at hgood
    rw [treeSize_toLocallyFinite] at hgood hbad hτ
    exact (not_le_of_gt hbad)
      (hN t.size ((le_max_left N 1).trans hτ) t rfl hgood)
  have hpK := hp k
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_sizeHeight B a') hK.measurableSet.compl] at hpK
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hsub).trans hpK)
  rw [ENNReal.toReal_ofReal (half_pos hη).le] at hr
  exact hr.trans_lt (half_lt_self hη)



theorem tendsto_sizeContour_prefix {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B)
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le)))) :
    Tendsto (fun k => (P k).map (sizeContour B a)) atTop
      (𝓝 (((excLaw θ).map (restrictPair ha.2.le)).map Prod.snd)) := by
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun k => P k) (fun _ => measurable_sizeContour B a)
    (fun _ => measurable_sizeHeight B a) ?_
    (tendsto_sizeHeight ha P hpair)
  intro ε hε
  simpa only [sizeContour, sizeHeight, ExactContour.contourHeightError_eq_dist] using
    tendsto_prefix_contour_error h ha P hsize hpair hε

open scoped Classical in


def initialExceed (a : ℝ≥0) (δ ε : ℝ) : Set C(Icc (0 : ℝ) (a : ℝ), ℝ) :=
  {f | ∃ t : Icc (0 : ℝ) (a : ℝ), (t : ℝ) ≤ δ ∧ ε < f t}

theorem isOpen_initialExceed (a : ℝ≥0) (δ ε : ℝ) :
    IsOpen (initialExceed a δ ε) := by
  have he : initialExceed a δ ε = ⋃ t : Icc (0 : ℝ) (a : ℝ),
      ⋃ (_ : (t : ℝ) ≤ δ), {f : C(Icc (0 : ℝ) (a : ℝ), ℝ) | ε < f t} := by
    ext f
    simp [initialExceed]
  rw [he]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (continuous_eval_const t)


theorem terminal_reflection (B : ℕ → ℝ) {n : ℕ} (t : PlaneTree) (ht : t.size = n)
    {δ ε : ℝ} (hδ : δ ≤ 1 / 2) (hε : 0 < ε)
    (hbad : ∃ x : Icc (0 : ℝ) 1, 1 - δ ≤ (x : ℝ) ∧
      ε < B n / n * treeContourLin t.toLocallyFinite (2 * (n : ℝ) * (x : ℝ))) :
    treeContourPath B n (1 / 2) (treeMirror t.toLocallyFinite) ∈ initialExceed (1 / 2) δ ε := by
  obtain ⟨x, hx, hbad⟩ := hbad
  rw [treeContourLin_toLocallyFinite] at hbad
  have hn : (0 : ℝ) < n := by rw [← ht]; exact_mod_cast PlaneTree.size_pos t
  have hN : ((2 * (t.size - 1) : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by have := PlaneTree.size_pos t; omega), ht]
    norm_num
    ring
  have htime : 2 * (n : ℝ) * (x : ℝ) < 2 * (n : ℝ) - 2 := by
    by_contra hnot
    have hh := PlaneTree.contourLin_of_end_le t (s := 2 * (n : ℝ) * (x : ℝ))
      (by rw [hN]; exact le_of_not_gt hnot)
    rw [hh, mul_zero] at hbad
    linarith
  let y : ℝ := (2 * (n : ℝ) - 2 - 2 * n * (x : ℝ)) / (2 * n)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by positivity)
  have hyδ : y ≤ δ := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
    have hh := mul_le_mul_of_nonneg_left hx hn.le
    nlinarith
  let s : Icc (0 : ℝ) ((1 / 2 : ℝ≥0) : ℝ) := ⟨y, hy0, by norm_num; linarith⟩
  refine ⟨s, hyδ, ?_⟩
  rw [treeMirror_toLocallyFinite, treeContourPath_toLocallyFinite]
  have hys : 2 * (n : ℝ) * (s : ℝ) = 2 * (n : ℝ) - 2 - 2 * n * (x : ℝ) := by
    dsimp [s, y]
    field_simp
  have hsizeR : 2 * ((t.size : ℝ) - 1) = 2 * (n : ℝ) - 2 := by rw [ht]; ring
  rw [hys, PlaneTree.contourLin_mirror t (by linarith)
    (by rw [hsizeR]; nlinarith [x.property.1]), hsizeR,
    show 2 * (n : ℝ) - 2 - (2 * n - 2 - 2 * n * (x : ℝ)) =
      2 * n * (x : ℝ) by ring]
  exact hbad


theorem sizeContour_zero (B : ℕ → ℝ) (a : ℝ≥0) (τ : LocallyFinite.Tree) :
    sizeContour B a τ ⟨0, le_rfl, a.coe_nonneg⟩ = 0 := by
  rw [sizeContour, treeContourPath, dite_eq_left (continuous_treeContourLin _)]
  change B (treeSize τ) / treeSize τ * treeContourLin τ (2 * (treeSize τ : ℝ) * 0) = 0
  rw [mul_zero, treeContourLin]
  split_ifs
  · simp [PlaneTree.contourLin, PlaneTree.contourAt_zero]
  · simp



theorem initial_small {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, δ ≤ (1 / 2 : ℝ) ∧ ∀ k,
      (P k).toMeasure.real
        ((sizeContour B (1 / 2)) ⁻¹' initialExceed (1 / 2) δ ε) ≤ η := by
  let a : ℝ≥0 := 1 / 2
  have ha : a ∈ Ioo (0 : ℝ≥0) 1 := by norm_num [a]
  obtain ⟨K, hK, hp⟩ := compact_containment
    (tendsto_sizeContour_prefix h ha P hsize hpair) hη
  let K' := K ∩ {f | f ⟨0, le_rfl, a.coe_nonneg⟩ = 0}
  have hK' : IsCompact K' := hK.inter_right (isClosed_eq (continuous_eval_const _) continuous_const)
  have hosc : ∃ δ > 0, ∀ f ∈ K', ∀ t : Icc (0 : ℝ) (a : ℝ),
      (t : ℝ) ≤ δ → |f t| ≤ ε := by
    let : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
    have heval : Continuous (fun p : K' × Icc (0 : ℝ) (a : ℝ) => p.1.val p.2) := by fun_prop
    obtain ⟨d, hd, hbd⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous heval) ε hε
    refine ⟨d / 2, half_pos hd, ?_⟩
    intro f hf t ht
    have hdist : dist ((⟨f, hf⟩ : K'), t)
        ((⟨f, hf⟩ : K'), (⟨0, le_rfl, a.coe_nonneg⟩ : Icc (0 : ℝ) (a : ℝ))) < d := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq,
        Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact ht.trans_lt (half_lt_self hd)
    have hh := hbd hdist
    change |f t - f ⟨0, le_rfl, a.coe_nonneg⟩| < ε at hh
    rw [hf.2, sub_zero] at hh
    exact hh.le
  obtain ⟨d, hd, hosc⟩ := hosc
  let δ := min d (1 / 2)
  refine ⟨δ, lt_min hd (by norm_num), min_le_right _ _, ?_⟩
  intro k
  have hsub : (sizeContour B a) ⁻¹' initialExceed a δ ε ⊆
      {τ | sizeContour B a τ ∉ K} := by
    rintro τ ⟨t, ht, hbad⟩ hmem
    have hh := hosc _ ⟨hmem, sizeContour_zero B a τ⟩ t (ht.trans (min_le_left _ _))
    exact (not_le_of_gt hbad) ((le_abs_self _).trans hh)
  have hpK := hp k
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_sizeContour B a) hK.measurableSet.compl] at hpK
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hpK)
  rw [ENNReal.toReal_ofReal hη.le] at hr
  exact hr



theorem terminal_small {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hmir : ∀ k, (P k).map ExactContour.treeMirror = P k)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, δ ≤ (1 / 2 : ℝ) ∧ ∀ᶠ k in atTop,
      (P k).toMeasure.real
        {τ | ∃ t : Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧
          ε < sizeContour B 1 τ t} ≤ η := by
  obtain ⟨δ, hδ, hδhalf, hp⟩ := initial_small h P hsize hpair hε hη
  refine ⟨δ, hδ, hδhalf, ?_⟩
  filter_upwards [hsize 1] with k hk
  let A := (sizeContour B (1 / 2)) ⁻¹' initialExceed (1 / 2) δ ε
  have hA : MeasurableSet A := (isOpen_initialExceed _ _ _).measurableSet.preimage
    (measurable_sizeContour B (1 / 2))
  have hfin : ∀ᵐ τ ∂(P k).toMeasure, 1 ≤ treeSize τ := hk
  have hsub : {τ | ∃ t : Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧
      ε < sizeContour B 1 τ t} ≤ᵐ[
      (P k).toMeasure] treeMirror ⁻¹' A := by
    filter_upwards [hfin] with τ hτ hbad
    have hpos : 0 < treeSize τ := hτ
    obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff τ).mpr (by
      by_contra hf
      have hz := treeSize_of_not_finiteVertices hf
      omega)
    rw [treeSize_toLocallyFinite] at hpos
    have hh : ∃ x : Icc (0 : ℝ) 1, 1 - δ ≤ (x : ℝ) ∧
        ε < B t.size / t.size *
          treeContourLin t.toLocallyFinite (2 * (t.size : ℝ) * (x : ℝ)) := by
      simpa only [sizeContour, treeSize_toLocallyFinite, treeContourPath,
        dite_eq_left (continuous_treeContourLin _), ContinuousMap.coe_mk] using hbad
    have hh' := terminal_reflection B t rfl hδhalf hε hh
    simpa only [A, Set.mem_preimage, sizeContour, treeMirror_toLocallyFinite,
      treeSize_toLocallyFinite, PlaneTree.size_mirror] using hh'
  have hmap : (P k).toMeasure (treeMirror ⁻¹' A) =
      (P k).toMeasure A := by
    rw [← Measure.map_apply measurable_treeMirror hA]
    exact congrArg (fun Q : ProbabilityMeasure LocallyFinite.Tree => Q.toMeasure A) (hmir k)
  have hle := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [hmap] at hle
  exact hle.trans (hp k)



theorem contourLin_nonneg (t : PlaneTree) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ t.contourLin s := by
  have hf := Nat.floor_le hs
  have hfl := Nat.lt_floor_add_one s
  apply add_nonneg <;> apply mul_nonneg
  · linarith
  · positivity
  · linarith
  · positivity

theorem sizeContour_nonneg {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (τ : LocallyFinite.Tree) (s : Icc (0 : ℝ) 1) :
    0 ≤ sizeContour B 1 τ s := by
  rw [sizeContour, treeContourPath, dite_eq_left (continuous_treeContourLin _)]
  change 0 ≤ B (treeSize τ) / treeSize τ * treeContourLin τ (2 * (treeSize τ : ℝ) * s)
  by_cases hz : treeSize τ = 0
  · simp [hz]
  apply mul_nonneg (div_nonneg (h.pos _ (Nat.pos_of_ne_zero hz)).le (Nat.cast_nonneg _))
  rw [treeContourLin]
  split_ifs
  · exact contourLin_nonneg _
      (by nlinarith [s.property.1, Nat.cast_nonneg (α := ℝ) (treeSize τ)])
  · exact le_rfl

/- Allow backward definitional equality to look through the local contour/path wrappers when
matching the mirror endpoint estimates. -/
set_option backward.isDefEq.respectTransparency false in
theorem tendsto_sizeContour {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hmir : ∀ k, (P k).map ExactContour.treeMirror = P k)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le)))) :
    Tendsto (fun k => (P k).map (sizeContour B 1)) atTop
      (𝓝 ((excLaw θ).map Prod.snd)) := by
  let Y : LocallyFinite.Tree → C(Icc (0 : ℝ) 1, ℝ) := sizeContour B 1
  let ν : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ) := (excLaw θ).map Prod.snd
  change Tendsto (fun k => (P k).map Y) atTop (𝓝 ν)
  let a : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2)
  have ha (j : ℕ) : 0 < a j ∧ a j < 1 := by
    have hj := Nat.cast_nonneg (α := ℝ) j
    have hd : (0 : ℝ) < j + 2 := by positivity
    constructor
    · exact sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
    · exact sub_lt_self _ (by positivity)
  have hatop : Tendsto a atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_atTop_add_const_right atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop).const_div_atTop (1 : ℝ))
    simpa only [sub_zero] using hh
  apply BGW.Skorokhod.tendsto_continuous_of_tendsto_restrict_of_oscillation
    (T := (1 : ℝ)) (fun k => P k)
    (fun _ => (show Measurable Y from measurable_sizeContour B 1))
    (by norm_num) (fun j => (ha j).1.le) (fun j => (ha j).2) hatop
  · intro j
    let a' : ℝ≥0 := ⟨a j, (ha j).1.le⟩
    have ha' : a' ∈ Ioo (0 : ℝ≥0) 1 := ⟨(ha j).1, (ha j).2⟩
    have ht := tendsto_sizeContour_prefix h ha' P hsize hpair
    have hseq (k : ℕ) : (P k).map
        (BGW.Skorokhod.restrictContinuous (ha j).2.le ∘ Y) =
        (P k).map (sizeContour B a') := by
      congr 1
      funext τ
      apply ContinuousMap.ext
      intro t
      dsimp only [Function.comp_def, BGW.Skorokhod.restrictContinuous, Y,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      simp only [sizeContour, treeContourPath, dite_eq_left (continuous_treeContourLin _),
        ContinuousMap.coe_mk]
    have hlim : ν.map
        (BGW.Skorokhod.restrictContinuous (ha j).2.le) =
        ((excLaw θ).map (restrictPair ha'.2.le)).map Prod.snd := by
      apply Subtype.ext
      change ((excLaw θ).toMeasure.map Prod.snd).map _ =
        ((excLaw θ).toMeasure.map (restrictPair ha'.2.le)).map Prod.snd
      erw [Measure.map_map
        (BGW.Skorokhod.lipschitzWith_one_restrictContinuous _).continuous.measurable
        measurable_snd, Measure.map_map measurable_snd (measurable_restrictPair _)]
      rfl
    erw [← hlim] at ht
    exact ht.congr fun k => (hseq k).symm
  · intro ε hε
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, _, hp⟩ := terminal_small h P hsize hmir hpair (half_pos hε) (half_pos hη)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hatop.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)))
    refine ⟨N, ?_⟩
    intro j hj
    have hnn : 0 ≤ limsup (fun k => (P k).toMeasure.real
        {τ | ε < ⨆ s : {s : Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)},
          dist (Y τ s.val) (Y τ ⟨a j, (ha j).1.le, (ha j).2.le⟩)}) atTop :=
      le_limsup_of_frequently_le (Frequently.of_forall fun _ => measureReal_nonneg)
        (isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    apply lt_of_le_of_lt _ (half_lt_self hη)
    apply limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun _ => measureReal_nonneg)
    filter_upwards [hp] with k hk
    have hsub : {τ | ε < ⨆ s : {s : Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)},
        dist (Y τ s.val) (Y τ ⟨a j, (ha j).1.le, (ha j).2.le⟩)} ⊆
        {τ | ∃ t : Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε / 2 < Y τ t} := by
      intro τ hbad
      by_contra hh
      have hb (t : Icc (0 : ℝ) 1) (ht : a j ≤ (t : ℝ)) : Y τ t ≤ ε / 2 :=
        le_of_not_gt (fun hb => hh ⟨t, (hN j hj).le.trans ht, hb⟩)
      have hdist : (⨆ s : {s : Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)},
          dist (Y τ s.val) (Y τ ⟨a j, (ha j).1.le, (ha j).2.le⟩)) ≤ ε := by
        let : Nonempty {s : Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)} :=
          ⟨⟨⟨a j, (ha j).1.le, (ha j).2.le⟩, le_rfl⟩⟩
        apply ciSup_le
        intro s
        rw [Real.dist_eq, abs_le]
        have hs0 := sizeContour_nonneg h τ s.val
        have ha0 := sizeContour_nonneg h τ ⟨a j, (ha j).1.le, (ha j).2.le⟩
        have hs := hb s.val s.property
        have haa := hb ⟨a j, (ha j).1.le, (ha j).2.le⟩ le_rfl
        change 0 ≤ Y τ s.val at hs0
        change 0 ≤ Y τ ⟨a j, (ha j).1.le, (ha j).2.le⟩ at ha0
        constructor <;> linarith
      exact (not_le_of_gt hbad) hdist
    exact (measureReal_mono hsub).trans hk



theorem tendsto_global_contour_error {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hmir : ∀ k, (P k).map ExactContour.treeMirror = P k)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < contourHeightError B (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, hp⟩ := compact_containment
    (tendsto_sizeContour h P hsize hmir hpair) (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_globalError_le_of_compact h K hK hε)
  filter_upwards [hsize (max N 1)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {τ | ε < contourHeightError B (treeSize τ) 1 τ} ≤ᵐ[
      (P k).toMeasure] {τ | sizeContour B 1 τ ∉ K} := by
    filter_upwards [hk] with τ hτ hbad
    intro hgood
    have hn : 0 < treeSize τ := (le_max_right N 1).trans hτ
    obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff τ).mpr (by
      by_contra hf
      have hz := treeSize_of_not_finiteVertices hf
      omega)
    dsimp only [sizeContour] at hgood
    rw [treeSize_toLocallyFinite] at hgood hbad hτ
    exact (not_le_of_gt hbad)
      (hN t.size ((le_max_left N 1).trans hτ) t rfl hgood)
  have hpK := hp k
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_sizeContour B 1) hK.measurableSet.compl] at hpK
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hsub).trans hpK)
  rw [ENNReal.toReal_ofReal (half_pos hη).le] at hr
  exact hr.trans_lt (half_lt_self hη)

/- As above, expose the local wrappers during backward unification of the terminal
error bounds. -/
set_option backward.isDefEq.respectTransparency false in
theorem tendsto_contour_height_stableDomain {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hmir : ∀ k, (P k).map ExactContour.treeMirror = P k)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le)))) :
    Tendsto (fun k => (P k).map (fun τ => (codingTriple B τ).2))
      atTop (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_sizeContour h P hsize hmir hpair) (continuous_id.prodMk continuous_id)
  have hlim : ((excLaw θ).map Prod.snd).map (fun f => (f, f)) =
      (excLaw θ).map (fun p => (p.2, p.2)) := by
    apply Subtype.ext
    exact Measure.map_map (measurable_id.prodMk measurable_id) measurable_snd
  erw [hlim] at ht
  have hseq (k : ℕ) : ((P k).map (sizeContour B 1)).map (fun f => (f, f)) =
      (P k).map (fun τ => (sizeContour B 1 τ, sizeContour B 1 τ)) := by
    apply Subtype.ext
    exact Measure.map_map (measurable_id.prodMk measurable_id) (measurable_sizeContour B 1)
  have ht' := ht.congr fun k => hseq k
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun k => P k) (fun _ => measurable_snd.comp (measurable_codingTriple B))
    (fun _ => (measurable_sizeContour B 1).prodMk (measurable_sizeContour B 1)) ?_ ht'
  intro ε hε
  have heq (τ : LocallyFinite.Tree) : (codingTriple B τ).2 =
      (sizeContour B 1 τ, sizeHeight B 1 τ) := by
    simp only [codingTriple, rescaledContour_eq_treeContourPath,
      rescaledHeight_eq_treeHeightPath, sizeContour, sizeHeight]
  have herr := tendsto_global_contour_error h P hsize hmir hpair hε
  simp only [contourHeightError_eq_dist] at herr
  simpa only [Function.comp_apply, heq, dist_prod_same_left, sizeContour, sizeHeight,
    dist_comm] using herr



theorem probability_size_tendsto (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist (f (treeSize τ)) c}) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf) ε hε)
  filter_upwards [hsize N] with k hk
  have hz : (P k).toMeasure {τ | ε < dist (f (treeSize τ)) c} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hk] with τ hτ
    exact not_lt_of_ge (hN (treeSize τ) hτ).le
  simp only [Measure.real, hz, ENNReal.toReal_zero]



theorem codingPair_scale {μ : PMF ℕ} {θ : ℝ} {B B' : ℕ → ℝ}
    (h : StableDomain μ θ B') (τ : LocallyFinite.Tree) :
    (codingTriple B τ).2 =
      ((B (treeSize τ) / B' (treeSize τ)) • (codingTriple B' τ).2.1,
       (B (treeSize τ) / B' (treeSize τ)) • (codingTriple B' τ).2.2) := by
  have hfactor : B (treeSize τ) / treeSize τ =
      (B (treeSize τ) / B' (treeSize τ)) * (B' (treeSize τ) / treeSize τ) := by
    by_cases hz : treeSize τ = 0
    · simp [hz]
    · field_simp [(h.pos _ (Nat.pos_of_ne_zero hz)).ne']
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    simp only [codingTriple, rescaledContour, ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, smul_eq_mul]
    rw [hfactor, mul_assoc]
  · apply ContinuousMap.ext
    intro t
    simp only [codingTriple, rescaledHeight, ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, smul_eq_mul]
    rw [hfactor, mul_assoc]



/-- Rescaling the norming rescales the global contour/height error by the absolute ratio. -/
theorem contourHeightError_scale {μ : PMF ℕ} {θ : ℝ} {B B' : ℕ → ℝ}
    (h : StableDomain μ θ B') (τ : LocallyFinite.Tree) :
    contourHeightError B (treeSize τ) 1 τ =
      |B (treeSize τ) / B' (treeSize τ)| * contourHeightError B' (treeSize τ) 1 τ := by
  have heq (C : ℕ → ℝ) : contourHeightError C (treeSize τ) 1 τ =
      dist (codingTriple C τ).2.1 (codingTriple C τ).2.2 := by
    rw [contourHeightError_eq_dist]
    change dist (sizeContour C 1 τ) (sizeHeight C 1 τ) = _
    simp only [sizeContour, sizeHeight, codingTriple, rescaledContour_eq_treeContourPath,
      rescaledHeight_eq_treeHeightPath]
    rfl
  rw [heq B, heq B', codingPair_scale h τ]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]

end
end BGW.StableTrees.LeafConditioning.ContourTransportAux
