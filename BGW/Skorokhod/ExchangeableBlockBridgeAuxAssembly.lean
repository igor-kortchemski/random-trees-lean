/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.ExchangeableBlockBridgeAuxGeometry
import BGW.Skorokhod.PolishTightness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Coupling error for a marked bridge

The error bound combines four probabilities on their exact marginals: the grid projection
error, failure of the source window, proximity of the uniform time to an endpoint, and
a crossing among the centered survivors.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

private theorem fringe_le {n : ℕ} (hn : 2 ≤ n) :
    volume.real {s : unitInterval | (s : ℝ) ≤ 2 / n ∨ 1 ≤ (s : ℝ) + 2 / n} ≤ 4 / n := by
  have hn' : 0 < (n : ℝ) := by positivity
  let d : ℝ := 2 / n
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hn)
  let l : unitInterval := ⟨d, hd, hd'⟩
  let u : unitInterval := ⟨1 - d, by linarith, by linarith⟩
  have he : {s : unitInterval | (s : ℝ) ≤ 2 / n ∨ 1 ≤ (s : ℝ) + 2 / n} = Iic l ∪ Ici u := by
    ext s
    change (s : ℝ) ≤ d ∨ 1 ≤ s + d ↔ (s : ℝ) ≤ d ∨ 1 - d ≤ s
    rw [sub_le_iff_le_add]
  rw [he]
  apply (measureReal_union_le _ _).trans
  simp only [measureReal_def, unitInterval.volume_Iic, unitInterval.volume_Ici, l, u,
    sub_sub_cancel, ENNReal.toReal_ofReal hd]
  dsimp only [d]
  exact le_of_eq (by ring)

/-- Each mesh gives a coupling with exact marginals and a bound uniform over thresholds. -/
theorem exists_grid_coupling {q : ℕ} (hq : 0 < q) (μ : ProbabilityMeasure (D 1 ℝ))
    (x : D 1 ℝ → Fin (4 * q) → ℝ) (hx : Measurable x)
    (hex : ∀ π : Equiv.Perm (Fin (4 * q)),
      μ.toMeasure.map (fun b i => x b (π i)) = μ.toMeasure.map x)
    (he : ∀ᵐ b ∂μ.toMeasure, b 0 = 0 ∧ b 1 = 0)
    (hincr : ∀ b (i : Fin (4 * q)), x b i = b (gridPoint (4 * q) (i.val + 1)) -
      b (gridPoint (4 * q) i.val) + 1 / (4 * q : ℕ))
    (W : ℝ → Set (D 1 ℝ)) (hW : ∀ e, MeasurableSet (W e))
    (hw : ∀ e b, b ∈ W e → ∃ u : unitInterval,
      (∀ t : unitInterval, (t : ℝ) ≤ u → |b t + (t : ℝ)| ≤ e) ∧
      ∀ t : unitInterval, (u : ℝ) + e ≤ t → |b t - (1 - (t : ℝ))| ≤ e)
    (B : unitInterval → D 1 ℝ) (hB : Measurable B)
    (hb : ∀ s t : unitInterval, B s t = (if s ≤ t then 1 else 0) - (t : ℝ)) :
    ∃ ν : ProbabilityMeasure (D 1 ℝ × unitInterval),
      ν.map Prod.fst = μ ∧ ν.map Prod.snd = ⟨volume, inferInstance⟩ ∧
      ∀ r > 0, ∀ e ≤ 1 / 4, ∀ c > 0,
        ν.toMeasure.real {z | r + (r + 8 * (r + e) + 2 / (4 * q : ℕ)) <
          dist z.1 (B z.2)} ≤
          μ.toMeasure.real {b | r ≤ dist (gridProjection (4 * q) b) b} +
          (1 - μ.toMeasure.real (W e)) + 4 / (4 * q : ℕ) +
          (μ.toMeasure.real {b | ∃ i, (∀ l, |x b l| ≤ |x b i|) ∧
            c ≤ ∑ l ∈ Finset.univ.erase i, x b l ^ 2} + 4 * c / r ^ 2) := by
  classical
  let n := 4 * q
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hn' : 0 < n := by omega
  let P := Equiv.Perm (Fin n)
  let : MeasurableSpace P := ⊤
  let : DiscreteMeasurableSpace P := ⟨fun _ => trivial⟩
  let : StandardBorelSpace (D 1 ℝ) := standardBorelSpace_D
  obtain ⟨I, hI, hmax⟩ := exists_mark hn' x hx
  obtain ⟨ξ, hsource, htime, hpath, hgraph⟩ := exists_marked_shuffle hn' μ x hx I hI hex
  let Z := (((D 1 ℝ × P) × unitInterval) × D 1 ℝ)
  let source (z : Z) := z.1.1
  let time (z : Z) := z.1.2
  let obs (z : Z) := (z.2, time z)
  have hsrc : Measurable source := measurable_fst.comp measurable_fst
  have htm : Measurable time := measurable_snd.comp measurable_fst
  have hobs : Measurable obs := measurable_snd.prodMk htm
  let ν := ξ.map obs
  have hfst : ν.map Prod.fst = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ν, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hobs]
    exact hpath
  have hsnd : ν.map Prod.snd = (⟨volume, inferInstance⟩ : ProbabilityMeasure unitInterval) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ν, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hobs]
    exact htime
  refine ⟨ν, hfst, hsnd, fun r hr e he' c hc => ?_⟩
  let A := {b : D 1 ℝ | r ≤ dist (gridProjection n b) b}
  let F := {s : unitInterval | (s : ℝ) ≤ 2 / n ∨ 1 ≤ (s : ℝ) + 2 / n}
  let C := crossingEvent x I r
  let E := {z : D 1 ℝ × unitInterval | r + (r + 8 * (r + e) + 2 / n) < dist z.1 (B z.2)}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    ((measurable_gridProjection n).dist measurable_id)
  have hF : MeasurableSet F := (measurableSet_le measurable_subtype_coe measurable_const).union
    (measurableSet_le measurable_const (measurable_subtype_coe.add_const _))
  have hC : MeasurableSet C := measurableSet_crossingEvent x hx I hI r
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_fst.dist (hB.comp measurable_snd))
  rw [← hpath] at he
  have hbad : obs ⁻¹' E ≤ᵐ[ξ.toMeasure]
      ((Prod.snd ⁻¹' A ∪ Prod.snd ⁻¹' (W e)ᶜ) ∪ time ⁻¹' F) ∪ source ⁻¹' C := by
    filter_upwards [hgraph, ae_of_ae_map measurable_snd.aemeasurable he] with z hz hend
    intro hfar
    by_contra! hgood
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hgood
    obtain ⟨⟨⟨hproj, hwin⟩, hinterior⟩, hcross⟩ := hgood
    obtain ⟨u, hl, hu⟩ := hw e _ hwin
    let y := x z.1.1.1
    let π := z.1.1.2
    let v (j : ℕ) := z.2 (gridPoint n j)
    have v0 : v 0 = 0 := by simpa [v, gridPoint] using hend.1
    have vn : v n = 0 := by simpa [v, gridPoint, (by positivity : (n : ℝ) ≠ 0)] using hend.2
    obtain ⟨H, hgrid⟩ := exists_grid_height hn v v0 vn y (I z.1.1.1) π
      (fun i => (hz.2 i).symm.trans (hincr z.2 i))
    have hsmall (j : ℕ) (hj : j ≤ n) :
        |shuffledPrefix (survivorRow y (I z.1.1.1)) π j| < r := by
      apply lt_of_not_ge
      intro hj'
      exact hcross (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, by omega⟩, hj, hj'⟩)
    have hi : 2 / (n : ℝ) < time z ∧ (time z : ℝ) + 2 / n < 1 := by
      simpa [F] using hinterior
    have hdist := projected_dist_le hq z.2 (B (time z)) (time z) u _ hz.1 he' hl hu
      (hb (time z)) (fun j hj => by rw [hgrid j hj]; exact (hsmall j hj).le) hi.1 hi.2
    have hd : dist z.2 (gridProjection n z.2) < r := by simpa [A, dist_comm] using hproj
    exact (not_lt_of_ge ((dist_triangle _ _ _).trans (add_le_add hd.le hdist))) hfar
  have hbound := ENNReal.toReal_mono (measure_ne_top ξ.toMeasure _)
    (measure_mono_ae hbad)
  have transport {α : Type} [MeasurableSpace α] {f : Z → α} (hf : Measurable f)
      {m : Measure α} (hm : ξ.toMeasure.map f = m) {T : Set α} (hT : MeasurableSet T) :
      ξ.toMeasure.real (f ⁻¹' T) = m.real T := by rw [← map_measureReal_apply hf hT, hm]
  change ν.toMeasure.real E ≤ _
  dsimp only [ν]
  rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hobs hE]
  refine hbound.trans ((measureReal_union_le _ _).trans ?_)
  have hsum := measureReal_union_le (μ := ξ.toMeasure)
    (Prod.snd ⁻¹' A ∪ Prod.snd ⁻¹' (W e)ᶜ) (time ⁻¹' F)
  have hsum' := measureReal_union_le (μ := ξ.toMeasure) (Prod.snd ⁻¹' A) (Prod.snd ⁻¹' (W e)ᶜ)
  have hmeasure := measure_crossingEvent_le hn μ.toMeasure x hx I hI hmax hr hc
  rw [transport (f := Prod.snd) (T := A) measurable_snd hpath hA,
    transport (f := Prod.snd) (T := (W e)ᶜ) measurable_snd hpath (hW e).compl,
    measureReal_compl (hW e)] at hsum'
  rw [transport (f := time) (T := F) htm htime hF] at hsum
  rw [transport (f := source) (T := C) hsrc hsource hC]
  have hfr := fringe_le hn
  change volume.real F ≤ _ at hfr
  rw [show μ.toMeasure.real univ = 1 by simp [measureReal_def]] at hsum'
  linarith only [hsum, hsum', hmeasure, hfr]

end BGW.Skorokhod.ExchangeableBlockBridge
