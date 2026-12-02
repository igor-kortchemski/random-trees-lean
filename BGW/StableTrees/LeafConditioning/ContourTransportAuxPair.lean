/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
public import BGW.StableTrees.JointExcursion
public import BGW.StableTrees.RealAttractionInteger
import all BGW.StableTrees.LeafConditioning.ContourTransportAuxEngine
import BGW.Probability.WeakConvergence
public import BGW.Skorokhod.ScalingMultiplication
import BGW.Skorokhod.MeasurableCylinders

/-!
# Norming transfer for stopped pairs

A joint stopped-pair limit transfers between equivalent stable normings by scalar Slutsky
convergence at the diverging random tree size.
-/

namespace BGW.StableTrees.LeafConditioning.ContourTransportAux

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.Skorokhod
open scoped ENNReal NNReal Topology

/-- Change the amplitude norming in both coordinates, away from zero normings. -/
theorem sizePair_scale (B B' : ℕ → ℝ) (a : ℝ≥0) (τ : LocallyFinite.Tree)
    (hB : B (treeSize τ) ≠ 0) (hB' : B' (treeSize τ) ≠ 0) :
    GeneralAFunctional.sizePair B' a τ =
      (mulPath (B (treeSize τ) / B' (treeSize τ))
        (GeneralAFunctional.sizePair B a τ).1,
       (B' (treeSize τ) / B (treeSize τ)) • (GeneralAFunctional.sizePair B a τ).2) := by
  apply Prod.ext
  · apply Skorokhod.ext
    intro t
    simp only [GeneralAFunctional.sizePair, TailPair.treePairPath,
      PathTail.treePrefixPath, Skorokhod.realStepPath, mulPath, coe_mk]
    field_simp [hB, hB']
  · apply ContinuousMap.ext
    intro t
    simp only [GeneralAFunctional.sizePair, TailPair.treePairPath, TailPair.treeHeightPath,
      dite_eq_left (TailPair.continuous_treeHeightLin _), ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, smul_eq_mul]
    field_simp [hB, hB']

/-- Joint stopped-pair convergence transfers to an equivalent monotone norming. -/
theorem tendsto_sizePair_of_ratio {μ : PMF ℕ} {θ : ℝ} {B B' : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (hdom : StableDomain μ θ B') (hratio : Tendsto (fun n => B n / B' n) atTop (𝓝 1))
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree)
    (hsize : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k).toMeasure, N ≤ treeSize τ)
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    (hpair : Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le)))) :
    Tendsto (fun k => (P k).map (GeneralAFunctional.sizePair B' a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  let E := D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) (a : ℝ), ℝ)
  let X : ℕ → LocallyFinite.Tree → E := fun _ => GeneralAFunctional.sizePair B a
  let R : LocallyFinite.Tree → ℝ := fun τ => B (treeSize τ) / B' (treeSize τ)
  let R' : LocallyFinite.Tree → ℝ := fun τ => B' (treeSize τ) / B (treeSize τ)
  have hratio' : Tendsto (fun n => B' n / B n) atTop (𝓝 1) := by
    simpa only [one_div, inv_div, inv_one] using hratio.inv₀ one_ne_zero
  have hZm : ∀ k, Measurable (X k) := fun _ => GeneralAFunctional.measurable_sizePair B a
  have hRm : Measurable R :=
    (measurable_from_top : Measurable (fun n : ℕ => B n / B' n)).comp measurable_treeSize
  have hR'm : Measurable R' :=
    (measurable_from_top : Measurable (fun n : ℕ => B' n / B n)).comp measurable_treeSize
  have hXR := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P hZm (fun _ => hRm) hpair
    (fun ε hε => ContourTransportAux.probability_size_tendsto P hsize hratio hε)
  have htriple := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P
    (fun k => (hZm k).prodMk hRm) (fun _ => hR'm) hXR
    (fun ε hε => ContourTransportAux.probability_size_tendsto P hsize hratio' hε)
  have hmul : Measurable (fun p : D (a : ℝ) ℝ × ℝ => mulPath p.2 p.1) := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (fun p : D (a : ℝ) ℝ × ℝ => mulPath p.2 p.1)
        (inferInstance : MeasurableSpace (D (a : ℝ) ℝ)) ≤ _
    rw [measurableSpace_eq_iSup_comap_eval (T := (a : ℝ)) (E := ℝ) (S := Set.univ)
      dense_univ a.coe_nonneg (by simp)]
    simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
      Function.comp_def]
    intro t _
    have hm : Measurable (fun p : D (a : ℝ) ℝ × ℝ => p.2 * p.1 t) :=
      measurable_snd.mul ((measurable_eval t).comp measurable_fst)
    exact hm.comap_le
  let G : (E × ℝ) × ℝ → E := fun z =>
    (mulPath z.1.2 z.1.1.1, z.2 • z.1.1.2)
  have hGm : Measurable G :=
    (hmul.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk
      (measurable_snd.smul measurable_fst.fst.snd)
  have hcont : ∀ z : E, ContinuousAt G ((z, (1 : ℝ)), (1 : ℝ)) := by
    intro z
    have hu : Tendsto (fun w : (E × ℝ) × ℝ => w.1.1.1)
        (𝓝 ((z, (1 : ℝ)), (1 : ℝ))) (𝓝 z.1) := continuousAt_fst.fst.fst
    have hk : Tendsto (fun w : (E × ℝ) × ℝ => w.1.2)
        (𝓝 ((z, (1 : ℝ)), (1 : ℝ))) (𝓝 1) := continuousAt_fst.snd
    have hw := tendsto_mulPath_one (f := z.1) (u := fun w : (E × ℝ) × ℝ => w.1.1.1)
      (k := fun w : (E × ℝ) × ℝ => w.1.2) a.coe_nonneg hu hk
    have hw' : ContinuousAt (fun w : (E × ℝ) × ℝ => mulPath w.1.2 w.1.1.1)
        ((z, (1 : ℝ)), (1 : ℝ)) := by
      change Tendsto _ (𝓝 ((z, (1 : ℝ)), (1 : ℝ))) (𝓝 (mulPath (1 : ℝ) z.1))
      rw [show mulPath (1 : ℝ) z.1 = z.1 from
        (Skorokhod.ext fun t => one_mul (z.1 t))]
      exact hw
    exact hw'.prodMk (continuousAt_snd.smul continuousAt_fst.fst.snd)
  let j : E → E × ℝ := fun x => (x, (1 : ℝ))
  let k : E × ℝ → (E × ℝ) × ℝ := fun x => (x, (1 : ℝ))
  have hj : Measurable j := measurable_id.prodMk measurable_const
  have hk : Measurable k := measurable_id.prodMk measurable_const
  have hcontLaw : ∀ᵐ z ∂(((excLaw θ).toMeasure.map
      (restrictPair (a := a) (T := 1) ha.2.le)).map j).map k, ContinuousAt G z := by
    erw [Measure.map_map hk hj]
    apply (ae_map_iff ((hk.comp hj).aemeasurable) (measurableSet_of_continuousAt G)).mpr
    exact ae_of_all _ fun z => hcont z
  have hs := BGW.Probability.tendsto_map_of_ae_continuousAt htriple
    (fun _ => hGm.aemeasurable) hcontLaw
  have hlim : ((((excLaw θ).map (restrictPair (a := a) (T := 1) ha.2.le)).map j).map k).map G =
      (excLaw θ).map (restrictPair (a := a) (T := 1) ha.2.le) := by
    apply Subtype.ext
    change (((((excLaw θ).toMeasure.map
      (restrictPair (a := a) (T := 1) ha.2.le)).map j).map k).map G) = _
    erw [Measure.map_map hGm hk, Measure.map_map (hGm.comp hk) hj]
    have hid : (fun x : E => G (k (j x))) = id := by
      funext x
      simp only [k, j, G, id_eq]
      apply Prod.ext
      · apply Skorokhod.ext
        intro t
        change (1 : ℝ) * x.1 t = x.1 t
        exact one_mul _
      · exact one_smul _ _
    simp only [Function.comp_def]
    change Measure.map (fun x : E => G (k (j x))) _ = _
    rw [hid, Measure.map_id]
    change _ = (excLaw θ).toMeasure.map (restrictPair (a := a) (T := 1) ha.2.le)
    rfl
  rw [hlim] at hs
  apply hs.congr'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
  filter_upwards [hsize (max N 1)] with k hk
  apply Subtype.ext
  change (((P k).toMeasure.map _).map G) = _
  rw [Measure.map_map hGm (((hZm k).prodMk hRm).prodMk hR'm)]
  apply Measure.map_congr
  exact hk.mono fun τ hτ => (sizePair_scale B B' a τ
    (hN (treeSize τ) ((le_max_left _ _).trans hτ)).ne'
    (hdom.pos (treeSize τ) ((le_max_right N 1).trans hτ)).ne').symm

end BGW.StableTrees.LeafConditioning.ContourTransportAux
