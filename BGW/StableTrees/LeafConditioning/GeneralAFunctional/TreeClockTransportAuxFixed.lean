/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
public import BGW.StableTrees.JointExcursion
public import BGW.StableTrees.RealAttractionInteger
import BGW.StableTrees.ExactPair
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.ScalingMultiplication
import BGW.Skorokhod.MeasurableCylinders

/-!
# Fixed-clock transfer between equivalent normings

Private transfer of a deterministic-clock walk/height limit between equivalent stable normings
for `TreeClockTransport`.
-/

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Skorokhod BGW.StableTrees.PathTail
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Topology

private theorem treePairPath_scale (B B' : ℕ → ℝ) (a : ℝ≥0) (n : ℕ)
    (τ : LocallyFinite.Tree) (hB : B n ≠ 0) (hB' : B' n ≠ 0) :
    TailPair.treePairPath B' n a τ =
      (mulPath (B n / B' n) (TailPair.treePairPath B n a τ).1,
       (B' n / B n) • (TailPair.treePairPath B n a τ).2) := by
  apply Prod.ext
  · apply BGW.Skorokhod.ext
    intro t
    simp only [TailPair.treePairPath, PathTail.treePrefixPath, Skorokhod.realStepPath,
      mulPath, coe_mk]
    field_simp [hB, hB']
  · apply ContinuousMap.ext
    intro t
    simp only [TailPair.treePairPath, TailPair.treeHeightPath,
      dite_eq_left (TailPair.continuous_treeHeightLin _), ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, smul_eq_mul]
    field_simp [hB, hB']

private theorem measurable_mulPath {a : ℝ≥0} :
    Measurable (fun p : D (a : ℝ) ℝ × ℝ => mulPath p.2 p.1) := by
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

private theorem deterministic_error {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → ProbabilityMeasure Ω) (y : ℕ → ℝ) (hy : Tendsto y atTop (𝓝 1)) :
    ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real {_ω | ε < dist (y k) 1})
      atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with k hk
  have he : {ω | ε < dist (y k) 1} = (∅ : Set Ω) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt_of_ge hk.le
  simp only [he, measure_empty, Measure.real, ENNReal.toReal_zero]

/-- Transfer a deterministic-clock prefix limit from a stable to an equivalent norming. -/
theorem tendsto_treePairPath_of_stableDomain {μ : PMF ℕ} {θ : ℝ} {B B' : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (hdom : StableDomain μ θ B') (hratio : Tendsto (fun n => B n / B' n) atTop (𝓝 1))
    (P : ℕ → ProbabilityMeasure LocallyFinite.Tree) (r : ℕ → ℕ)
    (hrtop : Tendsto r atTop atTop)
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    (ht : Tendsto (fun k => (P k).map (TailPair.treePairPath B' (r k) a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair (a := a) (T := 1) ha.2.le)))) :
    Tendsto (fun k => (P k).map (TailPair.treePairPath B (r k) a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair (a := a) (T := 1) ha.2.le))) := by
  let E := D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) (a : ℝ), ℝ)
  let X := fun k => TailPair.treePairPath B' (r k) a
  let R : ℕ → ℝ := fun k => B' (r k) / B (r k)
  let R' : ℕ → ℝ := fun k => B (r k) / B' (r k)
  have hR : Tendsto R atTop (𝓝 1) := by
    simpa only [R, Function.comp_apply, one_div, inv_div, inv_one] using
      (hratio.comp hrtop).inv₀ one_ne_zero
  have hR' : Tendsto R' atTop (𝓝 1) := hratio.comp hrtop
  have hZm : ∀ k, Measurable (X k) := fun k => TailPair.measurable_treePairPath _ _ _
  have hXR := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P hZm
    (fun _ => measurable_const) ht (deterministic_error P R hR)
  have htriple := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P
    (fun k => (hZm k).prodMk measurable_const) (fun _ => measurable_const) hXR
    (deterministic_error P R' hR')
  let G : (E × ℝ) × ℝ → E := fun z =>
    (mulPath z.1.2 z.1.1.1, z.2 • z.1.1.2)
  have hGm : Measurable G :=
    (measurable_mulPath.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk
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
  filter_upwards [hrtop.eventually hB.pos, hrtop.eventually_ge_atTop 1] with k hk hk'
  apply Subtype.ext
  change (((P k).toMeasure.map _).map G) = _
  rw [Measure.map_map hGm (((hZm k).prodMk measurable_const).prodMk measurable_const)]
  apply Measure.map_congr
  exact ae_of_all _ fun τ =>
    (treePairPath_scale B' B a (r k) τ (hdom.pos _ hk').ne' hk.ne').symm

end BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux
