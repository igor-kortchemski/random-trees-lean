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
import all BGW.StableTrees.LeafConditioning.ContourTransportAuxEngine
import all BGW.StableTrees.LeafConditioning.ContourTransportAuxPair
import all BGW.StableTrees.LeafConditioning.ContourTransportAuxTriple

/-!
# Contour transport at random tree size

Generic tree-law consequences of joint stopped walk/height convergence, size divergence and plane
mirror invariance.
-/

@[expose] public section
namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal NNReal Topology

/-- On every horizon `a ≤ 1`, the random-size pair path is the restriction of the walk and height
coordinates of the coding triple. -/
theorem sizePair_eq_restrictPair_codingTriple (B : ℕ → ℝ) {a : ℝ≥0} (ha : a ≤ 1)
    (τ : LocallyFinite.Tree) :
    GeneralAFunctional.sizePair B a τ =
      restrictPair ha ((codingTriple B τ).1, (codingTriple B τ).2.2) := by
  apply Prod.ext
  · rfl
  · ext t
    simp only [GeneralAFunctional.sizePair, TailPair.treePairPath, TailPair.treeHeightPath,
      dite_eq_left (TailPair.continuous_treeHeightLin _), codingTriple, rescaledHeight,
      restrictPair, ContinuousMap.coe_mk]
    rfl



/-- **Global contour/height error at random size.** If tree sizes eventually exceed every finite
threshold almost surely, the laws are mirror invariant, and the joint stopped walk/height pair
converges on every proper subinterval, then the global contour/height error vanishes in
probability. -/
theorem tendsto_global_contour_error_of_sizePair {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hmir : ∀ k, (P k).map ExactContour.treeMirror = P k)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < ExactContour.contourHeightError B (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  obtain ⟨B', hdom, hratio⟩ := ContourTransportAux.exists_stableDomain_ratio hc hne hB
  have hpair' : ∀ (a : ℝ≥0) (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B' a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := fun a ha =>
    ContourTransportAux.tendsto_sizePair_of_ratio hB hdom hratio P hsize ha (hpair a ha)
  have hstable := ContourTransportAux.tendsto_global_contour_error hdom P hsize hmir hpair'
    (half_pos hε)
  let E := fun (k : ℕ) => {τ | ε < ExactContour.contourHeightError B (treeSize τ) 1 τ}
  let F := fun (k : ℕ) => {τ | ε / 2 < ExactContour.contourHeightError B' (treeSize τ) 1 τ}
  let R := fun τ => B (treeSize τ) / B' (treeSize τ)
  let G := fun (k : ℕ) => {τ | (1 / 2 : ℝ) < dist (R τ) 1}
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_)
    (by simpa only [add_zero] using (hstable.add
      (ContourTransportAux.probability_size_tendsto P hsize hratio (half_pos one_pos))))
  calc
    (P k).toMeasure.real (E k) ≤ (P k).toMeasure.real (F k ∪ G k) := by
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      intro τ hτ
      by_cases hF : τ ∈ F k
      · exact Set.mem_union_left _ hF
      · refine Set.mem_union_right _ ?_
        by_contra hG
        have hr : dist (R τ) 1 ≤ 1 / 2 := le_of_not_gt hG
        have hr' : |R τ - 1| ≤ 1 / 2 := by simpa only [Real.dist_eq] using hr
        have habs : |R τ| ≤ 3 / 2 := by
          calc
            |R τ| = |(R τ - 1) + 1| := by ring_nf
            _ ≤ |R τ - 1| + |(1 : ℝ)| := abs_add_le _ _
            _ ≤ 3 / 2 := by linarith
        have he : ExactContour.contourHeightError B' (treeSize τ) 1 τ ≤ ε / 2 :=
          le_of_not_gt hF
        have hscale := ContourTransportAux.contourHeightError_scale (B := B) (B' := B') hdom τ
        change ε < ExactContour.contourHeightError B (treeSize τ) 1 τ at hτ
        rw [hscale] at hτ
        have hnonneg : 0 ≤ ExactContour.contourHeightError B' (treeSize τ) 1 τ := by
          rw [ExactContour.contourHeightError_eq_dist]
          exact dist_nonneg
        have hmul := mul_le_mul habs he hnonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
        change |R τ| * ExactContour.contourHeightError B' (treeSize τ) 1 τ ≤ _ at hmul
        dsimp only [R] at hmul
        linarith
    _ ≤ (P k).toMeasure.real (F k) + (P k).toMeasure.real (G k) := measureReal_union_le _ _

/-- The whole-interval contour and height jointly converge to the duplicated excursion height. -/
theorem tendsto_contourHeight_of_sizePair {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hmir : ∀ k, (P k).map ExactContour.treeMirror = P k)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le)))) :
    Tendsto (fun k => (P k).map (fun τ => (codingTriple B τ).2)) atTop
      (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨B', hdom, hratio⟩ := ContourTransportAux.exists_stableDomain_ratio hc hne hB
  have hpair' : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B' a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
    intro a ha
    exact ContourTransportAux.tendsto_sizePair_of_ratio hB hdom hratio P hsize ha (hpair a ha)
  let R : LocallyFinite.Tree → ℝ := fun τ => B (treeSize τ) / B' (treeSize τ)
  have hR : Measurable R :=
    (measurable_from_top : Measurable (fun n : ℕ => B n / B' n)).comp measurable_treeSize
  have ht := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
    P (fun _ => measurable_snd.comp (measurable_codingTriple B')) (fun _ => hR)
    (ContourTransportAux.tendsto_contour_height_stableDomain hdom P hsize hmir hpair')
    (fun ε hε => ContourTransportAux.probability_size_tendsto P hsize hratio hε)
  let G : (C(unitInterval, ℝ) × C(unitInterval, ℝ)) × ℝ →
      C(unitInterval, ℝ) × C(unitInterval, ℝ) := fun p => (p.2 • p.1.1, p.2 • p.1.2)
  have hG : Continuous G :=
    (continuous_snd.smul continuous_fst.fst).prodMk (continuous_snd.smul continuous_fst.snd)
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hG
  have hseq (k : ℕ) : ((P k).map (fun τ => ((codingTriple B' τ).2, R τ))).map G =
      (P k).map (fun τ => (codingTriple B τ).2) := by
    apply Subtype.ext
    change ((P k).toMeasure.map _).map G = _
    erw [Measure.map_map hG.measurable
      ((measurable_snd.comp (measurable_codingTriple B')).prodMk hR)]
    congr 1
    funext τ
    exact (ContourTransportAux.codingPair_scale hdom τ).symm
  have hlim : (((excLaw θ).map (fun p => (p.2, p.2))).map
      (fun p => (p, (1 : ℝ)))).map G = (excLaw θ).map (fun p => (p.2, p.2)) := by
    apply Subtype.ext
    change ((((excLaw θ).toMeasure.map (fun p => (p.2, p.2))).map
      (fun p => (p, (1 : ℝ)))).map G) = _
    erw [Measure.map_map hG.measurable (measurable_id.prodMk measurable_const),
      Measure.map_map (hG.measurable.comp (measurable_id.prodMk measurable_const))
        (measurable_snd.prodMk measurable_snd)]
    simp only [Function.comp_def, G, one_smul, id_eq]
    rfl
  erw [hlim] at hs
  exact hs.congr fun k => hseq k

/-- With the whole-interval walk limit, the full coding triple converges jointly to `(X,H,H)`. -/
theorem tendsto_codingTriple_of_sizePair {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    (hmir : ∀ k, (P k).map ExactContour.treeMirror = P k)
    (hpair : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))))
    (hwalk : Tendsto (fun k => (P k).map (fun τ => (codingTriple B τ).1)) atTop
      (𝓝 (levyExcLaw θ))) :
    Tendsto (fun k => (P k).map (codingTriple B)) atTop (𝓝 (excTripleLaw θ)) := by
  exact ContourTransportAux.tendsto_codingTriple hB P
    (sizePair_eq_restrictPair_codingTriple B) hpair hwalk
    (tendsto_contourHeight_of_sizePair hc hne hB P hsize hmir hpair)

end BGW.StableTrees.LeafConditioning
